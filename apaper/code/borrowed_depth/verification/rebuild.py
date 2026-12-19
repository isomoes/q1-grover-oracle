"""One protected Lean process group at a time; run from a repository or snapshot root."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from guards import CLAIMS, IMPORTS, THEORY, declarations, render, require


HERE = Path("apaper/code/borrowed_depth/verification")
CONFIG = [THEORY / p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
FAMILIES = ("Borrowed", "Minimum", "Permutation", "Swap", *IMPORTS)
ROOTS = [f"Q1GroverTest.{f}" for f in FAMILIES]
HEAVY = {
    "Q1Grover.Minimum.CoverData",
    "Q1Grover.Penalty.Rows",
}
SPLIT = {
    "Q1Grover.BorrowedProfile12": "5eaeca21e9d38a442e1960c13869b6057dc15688827eec14fb52ea8a4758eaa5",
    "Q1Grover.BorrowedProfile15": "f394dc7866ab07da90d24893b0379d38d4cd6dcc8e31a0d3621ad3b4f763e78d",
    "Q1Grover.BorrowedPair9": "7cd17d3dfaec047ca5507c04f8cb10ceeb474f893632199676897fa0874ddd4f",
}
PREFIXED = {
    "Q1Grover.Tradeoff.Boundary8": "1e85e2ada54eda8b27207654d8429e8e04525430e9f11a51197019e0dab4bbad",
    "Q1Grover.Tradeoff.Boundary9": "cd72aab489c0787d53c53e30a761cb8a6c3b8ed0102b2a4597a57d00080d32c9",
}
FILES = ("command", "stdout", "stderr", "resources", "exit", "systemd.log")


def closure(modules, roots):
    order, active = {}, set()

    def visit(name):
        if name in order:
            return
        require(
            name in modules and name not in active, ("missing module or cycle", name)
        )
        active.add(name)
        path = modules[name]
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                _, dep = line.split()
                if dep.startswith("Q1Grover"):
                    visit(dep)
                else:
                    require(dep == "Std" or dep.startswith("Mathlib."), (path, dep))
        active.remove(name)
        order[name] = path

    for root in roots:
        visit(root)
    require(
        order.keys() == modules.keys(),
        ("outside closure", modules.keys() - order.keys()),
    )
    return order


def modules():
    paths = set(THEORY.glob("Q1Grover*/Borrowed*.lean"))
    for name in FAMILIES[1:]:
        paths.update((THEORY / "Q1Grover" / name).rglob("*.lean"))
        paths.add(THEORY / "Q1GroverTest" / f"{name}.lean")
    items = {".".join(p.relative_to(THEORY).with_suffix("").parts): p for p in paths}
    require(len(items) == len(paths), "duplicate module")
    for name, digest in (PREFIXED | SPLIT).items():
        require(
            sha256(items[name].read_bytes()).hexdigest() == digest, (name, "unapproved")
        )
    return closure(items, ROOTS)


def guards(text, names):
    forbidden = {"admit", "sorry", "axiom", "native_decide", "implemented_by", "unsafe"}
    bad = forbidden.intersection(re.findall(r"\w+", text))
    require(not bad, bad)
    lines = text.splitlines()
    require(
        lines.count("#guard_msgs in") == text.count("#print axioms "), "unguarded query"
    )
    added = set()
    for i, line in enumerate(lines):
        if line != "#guard_msgs in":
            continue
        prefix, name, claim = lines[i - 1].split("'")
        require(prefix == "/-- info: " and claim.endswith(" -/"), name)
        quoted = lines[i + 1].split()
        require(len(quoted) == 3 and quoted[:2] == ["#print", "axioms"], line)
        require(("." + name).endswith("." + quoted[2]), (name, quoted[2]))
        require(name not in names and claim[1:-3] in CLAIMS, (name, claim))
        names[name] = claim[1:-3]
        added.add(name)
    return added


def plan():
    items, names, groups = modules(), {}, {}
    for module, path in items.items():
        try:
            added = guards(path.read_text(), names)
        except ValueError as exc:
            raise ValueError((path, str(exc))) from exc
        if module in ROOTS[4:]:
            family = path.stem
            expected = declarations(family).keys()
            require(added == expected, (path, added ^ expected))
            groups[family] = len(added)
    counts = Counter(names.values())
    return {
        "order": list(items),
        "modules": len(items),
        "claims": len(names),
        "new": groups,
        "counts": [counts[t] for t in CLAIMS],
        "roots": ROOTS,
    }


def controls():
    def rejects(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise ValueError("negative control accepted")

    items = modules()
    rejects(closure, items, ROOTS[:-1])
    rejects(closure, {m: p for m, p in items.items() if m != ROOTS[-1]}, ROOTS)
    text = items[ROOTS[-1]].read_text()
    rejects(guards, text + text, {})
    rejects(guards, text.replace(CLAIMS[0], "unexpected", 1), {})
    rejects(guards, text.replace("#guard_msgs in", "", 1), {})
    rejects(guards, text + "\nsorry", {})


def dependencies():
    pinned = {}
    for package in json.loads(CONFIG[-1].read_text())["packages"]:
        path = THEORY / ".lake/packages" / package["name"]
        rev = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=path, text=True
        ).strip()
        dirty = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"], cwd=path
        )
        require(not dirty and rev == package["rev"], path)
        pinned[package["name"]] = rev
    return pinned


def limit(module):
    return 8192 if module in HEAVY else 6144 if module in PREFIXED else 4096


def compiled(module):
    return (THEORY / ".lake/build/lib/lean" / module.replace(".", "/")).with_suffix(
        ".olean"
    )


def built(stdout, expected):
    lines = stdout.splitlines()
    require(
        lines
        and re.fullmatch(
            r"Build completed successfully \([1-9]\d* jobs\)\.", lines[-1]
        ),
        (expected, lines[-1:]),
    )
    found = []
    for line in lines[:-1]:
        fields = line.split(maxsplit=4)
        require(len(fields) == 5 and fields[0] == "✔" and fields[2] == "Built", line)
        found.append(fields[3])
    require(found == expected, ("unexpected builds", expected, found))


def build(mode, directory):
    start = time.monotonic()
    directory.mkdir()
    items = modules()
    details = plan()
    details["dependencies"] = dependencies()
    details["mode"] = mode
    details["initial_cache"] = (THEORY / ".lake/build").exists()
    (directory / "plan.json").write_text(json.dumps(details, indent=2) + "\n")
    clean = mode == "clean"
    if clean:
        require(not details["initial_cache"], "clean run needs a fresh checkout")
    else:
        require(details["initial_cache"], "workspace expects an existing cache")
    log = directory / "steps.jsonl"

    def run(label, seconds, mib, *command):
        remaining = 10800 - int(time.monotonic() - start)
        require(remaining > 0, "total time limit")
        out = directory / label
        argv = [
            "bash",
            str((HERE / "limited.sh").resolve()),
            str(out),
            str(min(seconds, remaining)),
            str(mib),
            "python3",
            "-EB",
            "../code/borrowed_depth/verification/sentry.py",
            *command,
        ]
        rc = subprocess.run(argv, cwd=THEORY, stderr=subprocess.PIPE, text=True)
        record = {"step": label, "status": rc.returncode}
        for key in FILES:
            if (out / key).is_file():
                record[key] = (out / key).read_text()
        if rc.returncode:
            record["manager"] = rc.stderr
        with log.open("a") as stream:
            print(json.dumps(record, ensure_ascii=False), file=stream)
        require(
            rc.returncode == 0
            and record.get("exit") == "0\n"
            and record.get("stderr") == ""
            and record.get("stdout"),
            (label, rc.stderr),
        )
        require(all(key in record for key in FILES), label)
        return record["stdout"]

    # Visit the full closure even with a warm cache. Otherwise a single Lake
    # invocation could rebuild several stale certificates in the same service.
    for m in items:
        text = run(m, 1200, limit(m), "lake", "build", m)
        if clean or "Built " in text:
            built(text, [m])
        else:
            built(text, [])
        require(compiled(m).is_file(), m)
    built(run("joint", 180, 4096, "lake", "build", *ROOTS), [])
    for f in IMPORTS:
        query = directory / f"{f}.lean"
        query.write_text("\n".join(render(f)) + "\n")
        label = f"query-{f}"
        run(label, 180, 2048, "lake", "env", "lean", "-j1", str(query))
        guarded = "\n".join(render(f, directory / label / "stdout")) + "\n"
        require(items[f"Q1GroverTest.{f}"].read_text() == guarded, f)
    require(details["dependencies"] == dependencies(), "dependencies changed")
    print(
        mode,
        details["modules"],
        "modules",
        details["claims"],
        "guards",
        details["counts"],
    )


if __name__ == "__main__":
    controls()
    if sys.argv[1:] == ["plan"]:
        print(json.dumps(plan(), indent=2))
    elif len(sys.argv) == 3 and sys.argv[1] in ("workspace", "clean"):
        build(sys.argv[1], Path(sys.argv[2]).resolve())
    else:
        raise SystemExit("rebuild.py plan | workspace NEW_DIR | clean NEW_DIR")
