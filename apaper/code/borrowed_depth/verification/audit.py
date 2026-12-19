"""Inspect protected runs and the eight proof targets. Never execute an archive."""

from collections import Counter
import json
from pathlib import Path
import re
import sys
import tarfile

from batches import OLD, original
from records import FILES, digest, read_step, require, serial, snapshot, step
from split_records import SENTRY, V, audit as split_checks


ROOT = Path("apaper/result/2026-12-18-borrowed-audit")
PRIOR = ROOT / "joint-01"
JOINT = ROOT / "joint-02"
THEORY = Path("apaper/theory")
FAMILIES = (
    "Borrowed",
    "Minimum",
    "Permutation",
    "Swap",
    "DirectSum",
    "Penalty",
    "Tradeoff",
    "Projection",
)
ROOTS = ["Q1GroverTest." + name for name in FAMILIES]
NEW = dict(DirectSum=81, Penalty=67, Tradeoff=91, Projection=27)
HEAVY = {"Minimum.CoverData", "Penalty.Rows"}
COUNTS = {
    "depends on axioms: [propext, Classical.choice, Quot.sound]": 588,
    "depends on axioms: [propext, Quot.sound]": 20,
    "depends on axioms: [propext]": 55,
    "does not depend on any axioms": 18,
}


def equal(a, b):
    require(a.stat().st_size > 0 and a.read_bytes() == b.read_bytes(), (a, b))


def controls():
    old = ROOT / "limits-01"
    new = ROOT / "limits-02"
    out = new / "results"
    trade = ROOT.with_name("2026-12-18-borrowed-tradeoff")
    swap = ROOT.with_name("2026-12-18-borrowed-swap")
    snapshot(
        old,
        "b030babb56746102278cfa56fd18b12d4b5010d48971cf3c4d742ee4763d6681",
        external=True,
        historic=tuple(
            "apaper/code/borrowed_depth/" + f
            for f in (
                "verification/limited.sh",
                "verification/stages.sh",
                "tradeoff/audit.py",
            )
        ),
    )
    snapshot(
        new,
        "1b303445a4fe4888fbeee087a79d332d54df98bbde45990e0e757b815a629668",
        external=True,
        historic=("apaper/code/borrowed_depth/check_audit.py",),
    )
    require((new / "exit").read_text() == "0\n", new)
    require(
        (new / "controls.log").read_text()
        == "controls passed\n" * 2 + "serial controls and evidence checks passed\n",
        new,
    )
    for folder, cases in (
        (old, dict(duplicate=1, invalid=2, workers=2)),
        (out, dict(cap=125, wall=125, reclaim=125)),
    ):
        for case, rc in cases.items():
            require((folder / f"{case}.exit").read_text() == f"{rc}\n", case)
    require("File exists" in (old / "duplicate.err").read_text(), old)
    require(
        (out / "reclaim.err").read_text() == "memory event or missing counter: high\n",
        "reclaim",
    )
    require(
        "high 491" in (trade / "partition-01/probe8/resources").read_text(), "probe"
    )
    require(not (out / "unsafe").exists(), out)
    for folder in old, out:
        for experiment, name, original in (
            ("tradeoff", "control", trade / "attempt-01/workspace"),
            ("swap", "controls", swap / "attempt-02/workspace"),
        ):
            actual = folder / experiment / f"{name}.jsonl"
            equal(actual, original / actual.name)
            equal(actual, actual.parent / "limits" / name / "stdout")
            require(not list(actual.parent.glob("part-*")), actual)
    for label in ("control", "18"):
        f = out / "independent" / f"{label}.out"
        equal(f, trade / "independent/attempt-01/logs" / f.name)
        equal(f, f.parent / "limits" / label / "stdout")
    equal(out / "fourteen/stdout", trade / "fourteen/audit.out")
    equal(
        out / "penalty/stdout",
        ROOT.with_name("2026-12-18-borrowed-penalty") / "attempt02/audit.jsonl",
    )
    equal(old / "check-b/stdout", out / "check/stdout")
    equal(old / "swap-check/stdout", out / "swap-check/stdout")
    require(
        (old / "q1-audit-a/stderr")
        .read_text()
        .endswith(
            "ValueError: 审计失败：apaper/result/2026-12-18-borrowed-tradeoff/partition-01/guard/stderr\n"
        ),
        old,
    )
    limits = {
        "tradeoff/limits/control": (315, 2048),
        "swap/limits/controls": (135, 2048),
        "independent/limits/18": (615, 2048),
        "independent/limits/control": (315, 2048),
        "nonzero": (15, 256),
        "q1-first-a": (300, 4096),
        "axioms-a": (300, 4096),
        "fourteen": (1200, 1024),
    }
    series = (
        (
            old,
            (
                "q1-first-a",
                "q1-audit-a",
                "axioms-a",
                "check-b",
                "swap-check",
                "tradeoff/limits/control",
                "swap/limits/controls",
            ),
        ),
        (
            out,
            (
                "nonzero",
                "check",
                "check-independent",
                "check-nine",
                "independent/limits/control",
                "independent/limits/18",
                "swap/limits/controls",
                "tradeoff/limits/control",
                "fourteen",
                "direct",
                "penalty",
                "frozen",
                "swap-check",
            ),
        ),
    )
    runs = []
    for folder, labels in series:
        require(
            {str(f.parent.relative_to(folder)) for f in folder.rglob("resources")}
            == set(labels),
            folder,
        )
        batch = []
        for label in labels:
            rc = {"q1-audit-a": 1, "nonzero": 19}.get(label, 0)
            data = read_step(folder / label)
            batch.append(
                step(data, *limits.get(label, (180, 512)), rc=rc, diagnostic=rc == 1)
            )
        print(folder, len(batch), "steps; peak", serial(batch), "bytes")
        runs.extend(batch)
    serial(runs)


def module_path(name):
    return (THEORY / name.replace(".", "/")).with_suffix(".lean")


def closure(folder):
    prior = folder == PRIOR
    entries = snapshot(
        folder,
        (
            "bec596008547f8bc389b3f96f3d7cdda0fdd097e1f8de7f61128449df6ef60bc"
            if prior
            else "PENDING_NEW_ARCHIVE"
        ),
        separate=("files", "plan.json"),
        historic=(V + "rebuild.py", *(str(module_path("Q1Grover." + m)) for m in OLD))
        if prior
        else (),
    )
    files = (folder / "files").read_text().splitlines()
    require(
        len(files) == len(entries) == (257 if prior else 263) and set(files) == entries,
        "archive",
    )
    plan = json.loads((folder / "plan.json").read_text())
    if prior:
        with tarfile.open(folder / "source.tar.gz") as pack:
            for name in OLD:
                raw = pack.extractfile(str(module_path("Q1Grover." + name))).read()
                require(raw == original(name), name)
    else:
        equal(PRIOR / "plan.json", folder / "plan.json")
    order = plan["order"]
    require(plan["roots"] == ROOTS and plan["new"] == NEW, plan["roots"])
    require(plan["modules"] == len(set(order)) == len(order) == 249, "modules")
    require(plan["counts"] == list(COUNTS.values()) and plan["claims"] == 681, "guards")
    require([str(module_path(name)) for name in order] == files[:249], "source list")
    deps, names, queries = {}, {}, {}
    for name in order:
        text = module_path(name).read_text()
        require(
            not re.search(
                r"\b(admit|sorry|axiom|native_decide|implemented_by|unsafe)\b", text
            ),
            name,
        )
        direct = set(re.findall(r"^import (Q1Grover\S+)$", text, re.MULTILINE))
        require(direct <= deps.keys(), (name, direct - deps.keys()))
        deps[name] = direct
        checks = re.findall(
            r"^/-- info: '([^']+)' (.+?) -/\n#guard_msgs in\n#print axioms (\S+)$",
            text,
            re.MULTILINE,
        )
        require(
            len(checks) == text.count("#print axioms ") == text.count("#guard_msgs in"),
            name,
        )
        for decl, claim, short in checks:
            require(("." + decl).endswith("." + short) and decl not in names, decl)
            names[decl] = claim
        family = name.split(".")[-1]
        if name in ROOTS and family in NEW:
            require(len(checks) == NEW[family], name)
            queries[family] = "".join(
                f"'{decl}' {claim}\n" for decl, claim, _ in checks
            )
    todo = ROOTS[:]
    reached = set()
    while todo:
        name = todo.pop()
        if name not in reached:
            todo.extend(deps[name])
            reached.add(name)
    require(
        reached == set(order) and dict(Counter(names.values())) == COUNTS, "closure"
    )
    packages = json.loads((THEORY / "lake-manifest.json").read_text())["packages"]
    plan["dependencies"] = {pkg["name"]: pkg["rev"] for pkg in packages}
    require(len(plan["dependencies"]) == 9, "dependencies")
    return plan, queries


def timeout_record(path, record):
    require(
        digest(path.with_suffix(".jsonl").read_bytes())
        == "81fa465c8b3e7d2c6229d5e9c24cd90e6f8ad876e933cb821d075778eae67036",
        path,
    )
    require(
        digest(path.with_suffix(".stderr").read_bytes())
        == "9a45b256b417db9032d5aa997404273ec22814fa83f3740d85f7c0e9fc5a93e1",
        path,
    )
    require(
        path.with_suffix(".exit").read_text() == "1\n"
        and path.with_suffix(".log").read_bytes() == b"",
        path,
    )
    require(
        record["step"] == "Q1Grover.BorrowedProfile12"
        and record["command"] == "3600 4096 lake build Q1Grover.BorrowedProfile12 \n"
        and record["exit"] == "1\n"
        and record["status"] == 1,
        path,
    )
    require(
        "Finished with result: timeout\n" in record["systemd.log"]
        and "code=killed/status=TERM" in record["systemd.log"]
        and "finished=" not in record["resources"]
        and record["manager"] == record["systemd.log"] + record["resources"],
        path,
    )
    print("joint-01 clean stopped at step 80: timeout, no final memory counters")


def mode(folder, name, plan, queries):
    clean = name == "clean"
    prior = folder == PRIOR
    path = folder / name
    expected = dict(plan, mode=name, initial_cache=not clean)
    require(json.loads(path.with_suffix(".json").read_text()) == expected, name)
    lines = path.with_suffix(".jsonl").read_text().splitlines()
    steps = (
        (ROOTS[-2:] if prior and not clean else plan["order"])
        + ["joint"]
        + [f"query-{family}" for family in NEW]
    )
    if prior and clean:
        require(len(lines) == 80, path)
        timeout_record(path, json.loads(lines.pop()))
        steps = steps[:79]
    else:
        require(path.with_suffix(".exit").read_text() == "0\n", name)
        require(path.with_suffix(".stderr").read_bytes() == b"", name)
        require(
            path.with_suffix(".log").read_text()
            == f"{name} 249 modules 681 guards [588, 20, 55, 18]\n",
            name,
        )
    require(len(lines) == len(steps), name)
    runs = []
    new = set()
    wrapper = "" if prior else SENTRY
    for label, line in zip(steps, lines, strict=True):
        record = json.loads(line)
        require(
            set(record) == {*FILES, "step", "status"}
            and record["step"] == label
            and record["status"] == 0,
            label,
        )
        if label.startswith("query-"):
            family = label[6:]
            require(
                re.fullmatch(
                    "180 2048 "
                    + re.escape(wrapper)
                    + r"lake env lean -j1 /[^ \n]+/"
                    + family
                    + r"\.lean \n",
                    record["command"],
                ),
                label,
            )
            require(record["stdout"] == queries[family], label)
            runs.append(step(record, 180, 2048))
            continue
        module = label.removeprefix("Q1Grover.")
        mib = (
            8192
            if module in HEAVY
            else (
                6144 if module in ("Tradeoff.Boundary8", "Tradeoff.Boundary9") else 4096
            )
        )
        targets = " ".join(ROOTS) if label == "joint" else label
        seconds = 3600 if prior else 180 if label == "joint" else 1200
        require(
            record["command"] == f"{seconds} {mib} {wrapper}lake build {targets} \n",
            label,
        )
        output = record["stdout"].splitlines()
        require(
            re.fullmatch(
                r"Build completed successfully \([1-9]\d* jobs\)\.", output[-1]
            ),
            label,
        )
        if label == "joint" or (not clean and not prior and len(output) == 1):
            require(len(output) == 1, label)
        else:
            new.add(label)
            require(
                len(output) == 2
                and re.fullmatch(
                    r"✔ \[\d+/\d+\] Built " + re.escape(label) + r" \(.+\)", output[0]
                ),
                label,
            )
        runs.append(step(record, seconds, mib))
    if not prior:
        require({"Q1Grover." + name for name in OLD} <= new, new)
    peak = serial(runs)
    wall = int((runs[-1][1] - runs[0][0]).total_seconds())
    require(wall <= 10800, name)
    print(
        folder.name,
        name,
        len(new),
        "new builds;",
        len(runs),
        "steps;",
        wall,
        "s between service timestamps;",
        "peak",
        peak,
        "bytes at",
        steps[next(i for i, r in enumerate(runs) if r[3] == peak)],
    )
    return runs


def selftest():
    data = read_step(ROOT / "limits-02/results/check")
    for bad in (
        dict(stdout=""),
        dict(exit="1\n"),
        dict(stderr="unexpected"),
        dict(resources=data["resources"].replace("high 0", "high 1")),
        dict(resources=data["resources"].replace("oom_kill 0\n", "")),
        dict(
            resources=data["resources"].replace(
                "memory.swap.max=0", "memory.swap.max=max"
            )
        ),
        dict(resources=data["resources"].replace("memory.peak=", "peak=")),
    ):
        try:
            step({**data, **bad}, 180, 512)
        except ValueError:
            continue
        raise ValueError(("negative control accepted", bad))


if __name__ == "__main__":
    require(
        sys.argv[1:] in ([], ["controls"], ["prior"], ["clean"]),
        "audit.py [controls|prior|clean]",
    )
    selftest()
    if sys.argv[1:] in ([], ["controls"]):
        controls()
    if sys.argv[1:] != ["controls"]:
        plan, queries = closure(PRIOR)
        runs = mode(PRIOR, "workspace", plan, queries) + mode(
            PRIOR, "clean", plan, queries
        )
        runs += split_checks()
        if sys.argv[1:] != ["prior"]:
            current = closure(JOINT)
            require(current == (plan, queries), "changed guard or plan")
            runs += mode(JOINT, "clean", *current)
            if not sys.argv[1:]:
                runs += mode(JOINT, "workspace", *current)
        serial(runs)
        print(
            "249 modules, 681 distinct guards",
            list(COUNTS.values()),
            "new queries",
            NEW,
            "9 pinned dependencies",
        )
