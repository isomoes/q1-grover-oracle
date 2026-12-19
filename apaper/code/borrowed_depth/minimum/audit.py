"""Check the saved arbitrary-depth extension, without running the archives.

From the project root: python3 -B -m apaper.code.borrowed_depth.minimum.audit
"""

from hashlib import sha256
import json

from ..check_audit import AUDIT, CODE, THEORY, record, require, snapshot


HERE = record("minimum")
VERIFY = HERE / "verify-01"
SRC = CODE / "minimum"
LEAN = THEORY / "Q1Grover/Minimum"
TEST = THEORY / "Q1GroverTest/Minimum.lean"
STAGES = {
    "catalog": ("catalog",),
    "projection": ("catalog", "projection"),
    "independent": ("independent",),
    "filter": ("catalog", "projection", "filters"),
    "local": ("catalog", "local"),
}


def digests(path, expected):
    lines = path.read_text().splitlines()
    wanted = {f"{sha256(p.read_bytes()).hexdigest()}  {p}" for p in expected}
    require(len(lines) == len(wanted) and set(lines) == wanted, path)


def sources():
    census = record("depth") / "census.jsonl"
    rows = {name: HERE / f"{name}-01/rows.jsonl" for name in STAGES}
    scripts = {SRC / "emit_cover.py", SRC / "replay.sh"}
    for name, deps in STAGES.items():
        folder = rows[name].parent
        prefix = "" if name == "catalog" else f"{name}-"
        code = {SRC / f"{item}.py" for item in deps}
        scripts.update(code)
        snapshot(folder / "source.tar.gz", code | {HERE / f"{prefix}protocol.md"})
        inputs = {census} if name == "catalog" else {rows["catalog"]}
        if name in ("independent", "filter"):
            inputs.add(rows["projection"])
        digests(folder / "inputs.sha256", inputs)
        require((folder / "exit").read_bytes() == b"0\n", folder)
        require(not (folder / "stderr").read_bytes(), folder)

    new = set(LEAN.glob("*.lean")) | {TEST}
    archive = VERIFY / "source.tar.gz"
    snapshot(archive, new | scripts | {HERE / "verification-protocol.md"})
    cover = LEAN / "CoverData.lean"
    digests(
        VERIFY / "inputs.sha256",
        {census, AUDIT / "lean-source.tar.gz", archive, cover, *rows.values()},
    )
    print(f"Six snapshots match; {len(new)} additional Lean modules")
    return new, rows, cover


def replay(rows, cover):
    results = {f"{name}.jsonl": path for name, path in rows.items()}
    results["CoverData.lean"] = cover
    folder = VERIFY / "replay"
    require((VERIFY / "replay.exit").read_bytes() == b"0\n", "replay status")
    log = [f"identical {name}" for name in results] + ["completed"]
    require((VERIFY / "replay.log").read_text().splitlines() == log, "replay log")
    files = {}
    for name, ref in results.items():
        files[name] = ref.read_bytes()
        require(files[name], ref)
        files[f"{name}.exit"] = b"0\n"
        files[f"{name}.stderr"] = b""
    require({p.name: p.read_bytes() for p in folder.iterdir()} == files, folder)
    print("Six identical outputs, including CoverData.lean")


def tables(rows):
    def read(name):
        return [json.loads(x) for x in rows[name].read_bytes().splitlines()]

    catalog = read("catalog")
    groups = [r for r in catalog if "new_maps" in r]
    cases = [r for r in catalog if "rows" in r]
    other = read("independent")
    require((len(catalog), len(groups), len(cases), len(other)) == (13, 4, 9, 13), rows)
    require([r["n"] for r in cases] == [3] + [4] * 8, "representative widths")
    require(len({tuple(r["rows"]) for r in cases}) == 9, "duplicate representative")
    model = (LEAN / "Model.lean").read_text().splitlines()
    terms = [line.strip() for line in model if line.lstrip().startswith("[[(")]
    for r, term in zip(cases, terms, strict=True):
        require(len(r["witness"]) == r["depth"] == 6, r)
        word = [[tuple(gate) for gate in layer] for layer in r["witness"]]
        require(term[:-1] == str(word).replace(" ", ""), ("representative", r["rows"]))
    for n, (r, s) in enumerate(zip(groups, other[:4], strict=True), 1):
        require(r["n"] == s["n"] == n, n)
        maps = r["new_maps"]
        require([sum(maps[:i]) for i in range(1, 8)] == s["reachable"], n)
        require(sum(maps) == r["size"] == (1, 6, 168, 20160)[n - 1], n)
        hard = [c for c in cases if c["n"] == n]
        require(len(hard) == r["residual"] == s["orbits"] == (0, 0, 1, 8)[n - 1], n)
        count = sum(c["size"] for c in hard)
        require(count == s["residual"] == sum(maps[6:]) == (0, 0, 2, 234)[n - 1], n)
        print(f"n={n}: {r['size']} maps; {count} at six layers in {len(hard)} orbits")

    control, *projection = read("projection")
    require(control == {"controls": 7, "patterns": 5937}, control)
    require(other[4]["patterns"] == 5937, other[4])
    for r, p, t, f in zip(
        cases[1:], projection, other[5:], read("filter"), strict=True
    ):
        require(r["rows"] == p["rows"] == t["rows"] == f["rows"], r)
        require(p["unchanged"] == t["unchanged"] >= f["candidates"] > 0, r)
        require(p["supported"] == 0 and p["example"] is None, p)
        require(t["local"] == t["joint"] == [0, t["joint"][1], 0, t["joint"][1]], t)
        require(t["joint"][1] > 0, t)
        require(f["codes"] == 5649 and f["counts"] == [0] * 6, f)
    checks = read("local")
    for r, loc in zip(cases, checks, strict=True):
        n = r["n"]
        require(loc["rows"] == r["rows"] and loc["outer"] == (49 if n == 3 else 625), r)
        require(loc["both"] == 0 and loc["distinct"] > 0, loc)
        require(len(loc["prefixes"]) == n + 1 and loc["prefixes"][-1] > 0, loc)
        for i in range(n):
            for j in range(n):
                val = r["rows"][i] & loc["dual"][j]
                require(val.bit_count() % 2 == (i == j), ("inverse transpose", r))
    require([v["wide"] for v in checks] == [0, 0, 0, 0, 32, 6, 0, 0, 36], checks)
    print("Nine local exclusions; omitting distinct starts leaves 32, 6, 36 candidates")


def declarations(new):
    public = set()
    for path in new:
        text = path.read_text()
        words = "".join(c if c.isalnum() or c == "_" else " " for c in text).split()
        forbidden = {"sorry", "admit", "axiom", "native_decide"} & set(words)
        require(not forbidden, (path, forbidden))
        # Each theorem file here uses one namespace and an explicit header.
        ns = None
        for line in text.splitlines():
            if line.startswith("namespace "):
                ns = line.split()[1]
            elif line.startswith("theorem "):
                require(ns and path != TEST, path)
                public.add(ns + "." + line.split()[1])
    counts = {
        "depends on axioms: [propext, Classical.choice, Quot.sound]": 0,
        "depends on axioms: [propext, Quot.sound]": 0,
        "depends on axioms: [propext]": 0,
        "does not depend on any axioms": 0,
    }
    lines = TEST.read_text().splitlines()
    guarded = set()
    for i, line in enumerate(lines):
        if not line.startswith("#print axioms "):
            continue
        name = "Q1Grover.Borrowed.Minimum." + line.split()[2]
        require(lines[i - 1] == "#guard_msgs in" and name not in guarded, name)
        guarded.add(name)
        prefix, full, claim = lines[i - 2].split("'")
        require(prefix == "/-- info: " and full == name and claim.endswith(" -/"), name)
        counts[claim[1:-3]] += 1
    require(public == guarded and len(guarded) == 66, public ^ guarded)
    require(lines.count("#guard_msgs in") == 66, TEST)
    require(list(counts.values()) == [42, 12, 9, 3], counts)
    print(f"All {len(guarded)} public theorem declarations guarded")


def build(new):
    modules = {
        ".".join(p.relative_to(THEORY).with_suffix("").parts): p
        for p in new | set(THEORY.glob("Q1Grover*/Borrowed*.lean"))
    }
    pending = ["Q1GroverTest.Borrowed", "Q1GroverTest.Minimum"]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        for line in modules[name].read_text().splitlines():
            if line.startswith("import Q1Grover"):
                pending.append(line.split()[1])
    require(seen == modules.keys() and len(seen) == 177, seen ^ modules.keys())
    for label, jobs in (("workspace", 947), ("lean", 863)):
        require((VERIFY / f"{label}.exit").read_bytes() == b"0\n", label)
        lines = (VERIFY / f"{label}.log").read_text().splitlines()
        require(lines[-1] == f"Build completed successfully ({jobs} jobs).", label)
        if label == "lean":
            built = set()
            for line in lines[:-1]:
                mark, job, action, name, _ = line.split(maxsplit=4)
                require(
                    mark == "✔" and job.endswith("/863]") and action == "Built", line
                )
                require(name not in built, name)
                built.add(name)
            require(built == seen, seen ^ built)
    print(f"Two entry points: {len(seen)} local modules in closure and clean build")


if __name__ == "__main__":
    new, rows, cover = sources()
    replay(rows, cover)
    tables(rows)
    declarations(new)
    build(new)
