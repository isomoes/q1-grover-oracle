"""Read-only checks of both permutation runs and the three-target Lean build.

Run from the project root: python3 -B -m apaper.code.borrowed_depth.permutation.audit
"""

import json
from math import factorial
from pathlib import Path

from ..check_audit import AUDIT, CODE, THEORY, contents, live, record, require, snapshot
from ..minimum.audit import VERIFY, digests


HERE = record("permutation")
FIRST, SECOND = (HERE / f"attempt-{n:02d}" for n in (1, 2))
SRC = CODE / "permutation"
TEST = THEORY / "Q1GroverTest/Permutation.lean"
NS = "Q1Grover.Borrowed.Permutation"


def sources():
    old = AUDIT / "lean-source.tar.gz"
    minimum = VERIFY / "source.tar.gz"
    first, second = (p / "source.tar.gz" for p in (FIRST, SECOND))
    digests(FIRST / "inputs.sha256", {old, minimum, first})
    digests(SECOND / "inputs.sha256", {first, FIRST / "rows.jsonl", second})
    new = set((THEORY / "Q1Grover/Permutation").glob("*.lean")) | {TEST}
    check = SRC / "check.py"
    common = {HERE / "protocol.md", SRC / "schedule.py", check}
    snapshot(second, common | {HERE / "control-protocol.md"})
    original = contents(first)
    before = original.pop(str(check))
    expected = {str(p): p.read_bytes() for p in (new | common) - {check}}
    require(original == expected and len(new) == 7, first)

    # The second run amended only the controls, before the zero-input example.
    def sections(code):
        left, rest = code.split(b"\ndef controls():\n")
        middle, right = rest.split(b"\n    emit(three_cycle=")
        return left, middle, right

    a, b, c = sections(before)
    x, y, z = sections(check.read_bytes())
    require(a == x and c == z and b != y, "change outside controls")
    require(
        b"if all(simulate(word, x)" in b and b"outputs = tuple(simulate" in y, check
    )
    previous = set(THEORY.glob("Q1Grover*/Borrowed*.lean"))
    extra = set((THEORY / "Q1Grover/Minimum").glob("*.lean"))
    extra.add(THEORY / "Q1GroverTest/Minimum.lean")
    require((len(previous), len(extra)) == (154, 23), "earlier modules")
    for archive, paths in ((old, previous), (minimum, extra)):
        data = {k: v for k, v in contents(archive).items() if k.endswith(".lean")}
        require(
            {name: live(Path(name), raw) for name, raw in data.items()}
            == {str(p): p.read_bytes() for p in paths},
            archive,
        )
    print("Four snapshots checked; only controls changed between the two scripts")
    return previous | extra | new, new


def outputs():
    saved = []
    for folder, size in ((FIRST, 22), (SECOND, 23)):
        for prefix in ("", "replay."):
            require((folder / (prefix + "exit")).read_bytes() == b"0\n", folder)
            require(not (folder / (prefix + "stderr")).read_bytes(), folder)
        data = (folder / "rows.jsonl").read_bytes()
        require(data == (folder / "replay.jsonl").read_bytes(), folder)
        require(len(data.splitlines()) == size, folder)
        saved.append(data)
    require(saved[1].split(b"\n", 1)[1] == saved[0], "old observations changed")
    print("22 and 23 rows identical to replays; 22 shared rows identical")
    return [json.loads(line) for line in saved[1].splitlines()]


def matrix(n, word):
    rows = [1 << i for i in range(n)]
    for layer in word:
        used = set()
        for i, j in layer:
            require(0 <= i < n and 0 <= j < n and i != j, layer)
            require(not used.intersection((i, j)), layer)
            used.update((i, j))
            rows[j] ^= rows[i]
    return rows


def controls(basic, cycle, clean):
    total = sum(6**k for k in range(7))
    require(
        basic
        == dict(
            basic=[0, 0, 3], rejected=6, illegal=4, serial_words=total, inputs=8 * total
        ),
        basic,
    )
    require(
        cycle
        == dict(
            three_cycle=[1, 2, 0], serial_counts=[0] * 6 + [90], rotation_classes=30
        ),
        cycle,
    )
    rows = matrix(6, clean["word"])
    require(len(clean["word"]) == 4 and rows == [26, 52, 41, 32, 8, 16], rows)

    def evaluate(m, x):
        return sum(((r & x).bit_count() % 2) << i for i, r in enumerate(m))

    tests = [
        (x, evaluate(rows, x), evaluate([2, 4, 1, 8, 16, 32], x)) for x in range(64)
    ]
    errors = [list(t) for t in tests if t[1] != t[2]]
    require(clean["strict_inputs"] == len(tests), clean)
    require(clean["strict_failures"] == len(errors) == 48, clean)
    require(clean["first"] == errors[0] == [8, 21, 8], clean)
    require(clean["clean_passes"] == errors[0][0] == 8, clean)
    print(
        f"Controls: {total} words, {8 * total} inputs, 90 hits, 30 classes; "
        f"{len(errors)}/64 strict failures"
    )


def histogram(n, partitions=False):
    if partitions:
        counts = [1] + [0] * n
        for size in range(1, n + 1):
            for i in range(size, n + 1):
                counts[i] += counts[i - size]
        total, involutions = counts[n], 1 + n // 2
    else:
        total = factorial(n)
        involutions = sum(
            total // (factorial(n - 2 * k) * 2**k * factorial(k))
            for k in range(n // 2 + 1)
        )
    return [1, 0, 0, involutions - 1, 0, 0, total - involutions]


def tables(search, construction):
    census = [
        json.loads(x)
        for x in (record("depth") / "census.jsonl").read_bytes().splitlines()
    ]
    two = [1, 1] + [r["full_two"] for r in census if r.get("n") == 1 and "b" in r]
    buckets = [1, 1, 3, 25, 343, 3651, 57841]
    joins = [1, 1, 25, 259, 8587, 163831, 6487711]
    for n, r in enumerate(search):
        layers = sum(
            factorial(n) // (factorial(n - 2 * k) * factorial(k))
            for k in range(n // 2 + 1)
        )
        require(r["width"] == n and r["layers"] == layers and r["two"] == two[n], r)
        require(r["column_sets"] == buckets[n] and r["joined"] == joins[n], r)
        require(r["tested"] == layers * two[n] and r["depths"] == histogram(n), r)
        require(r["by_data"] == [histogram(i) for i in range(n + 1)], r)
    depths = [sum(r["depths"][i] for r in search) for i in (0, 3, 6)]
    splits = sum(sum(row) for r in search for row in r["by_data"])
    tests = sum(r["tested"] for r in search)
    require(
        (depths, splits, tests, sum(joins)) == ([7, 113, 754], 1079, 23120921, 6660415),
        "permutation totals",
    )
    print(
        f"{sum(depths)} permutations with depth counts {depths}; {splits} split cases; "
        f"{tests} prefixes, {sum(joins)} joins"
    )
    for n, r in enumerate(construction):
        require(r["data"] == n and r["mode"] == ("partitions" if n > 8 else "all"), r)
        require(r["depths"] == histogram(n, n > 8), r)
        require(r["count"] == sum(r["depths"]) and r["inputs"] == r["count"] << n, r)
        p = [(i + 1) % n for i in range(n)]
        require(r["example"] == p and matrix(n, r["word"]) == [1 << j for j in p], r)
        require(len(r["word"]) == 3 * min(2, max(0, n - 1)), r)
        require(sum(map(len, r["word"])) == 3 * max(0, n - 1), r)
    counts = [
        sum(r["count"] for r in construction if (r["data"] > 8) == flag)
        for flag in (False, True)
    ]
    inputs = sum(r["inputs"] for r in construction)
    require((counts, inputs) == ([46234, 205], 11505851), "constructor totals")
    print(f"{counts[0]} labeled and {counts[1]} cycle-type examples; {inputs} inputs")


def build_log(label, jobs):
    require((FIRST / f"{label}.exit").read_bytes() == b"0\n", label)
    lines = (FIRST / f"{label}.log").read_text().splitlines()
    require(lines.pop() == f"Build completed successfully ({jobs} jobs).", label)
    return lines


def build(paths):
    modules = {".".join(p.relative_to(THEORY).with_suffix("").parts): p for p in paths}
    pending = [
        "Q1GroverTest." + name for name in ("Borrowed", "Minimum", "Permutation")
    ]
    reached = set()
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(
                line.split()[1]
                for line in modules[name].read_text().splitlines()
                if line.startswith("import Q1Grover")
            )
    require(reached == modules.keys() and len(reached) == 184, reached ^ modules.keys())
    build_log("workspace", 1387)
    built = set()
    for line in build_log("lean", 1368):
        mark, job, action, name, _ = line.split(maxsplit=4)
        require(mark == "✔" and job.endswith("/1368]") and action == "Built", line)
        require(name not in built, name)
        built.add(name)
    require(built == reached, built ^ reached)
    print(f"Three entry points: {len(built)} local modules in closure and clean build")


def declarations(paths, new):
    public, names, added = set(), set(), set()
    claims = (
        "depends on axioms: [propext, Classical.choice, Quot.sound]",
        "depends on axioms: [propext, Quot.sound]",
        "depends on axioms: [propext]",
        "does not depend on any axioms",
    )
    all_counts, new_counts = [0] * 4, [0] * 4
    for path in paths:
        text = path.read_text()
        words = "".join(c if c.isalnum() or c == "_" else " " for c in text).split()
        forbidden = {"sorry", "admit", "axiom", "native_decide"} & set(words)
        require(not forbidden, (path, forbidden))
        lines = text.splitlines()
        if path in new and path != TEST:
            require(
                [s for s in lines if s.startswith("namespace ")] == [f"namespace {NS}"],
                path,
            )
            public.update(
                NS + "." + s.split()[1] for s in lines if s.startswith("theorem ")
            )
        require(lines.count("#guard_msgs in") == text.count("#print axioms "), path)
        for i, line in enumerate(lines):
            if line != "#guard_msgs in":
                continue
            prefix, full, claim = lines[i - 1].split("'")
            require(prefix == "/-- info: " and claim.endswith(" -/"), full)
            cmd, kind, short = lines[i + 1].split()
            require((cmd, kind) == ("#print", "axioms") and full not in names, full)
            require(("." + full).endswith("." + short), full)
            names.add(full)
            index = claims.index(claim[1:-3])
            all_counts[index] += 1
            if path in new:
                require(path == TEST and full == NS + "." + short, full)
                added.add(full)
                new_counts[index] += 1
    require(public == added and new_counts == [21, 0, 0, 4], public ^ added)
    require(len(names) == 388 and all_counts == [337, 19, 19, 13], all_counts)
    print(
        f"{len(added)} public permutation theorems guarded; {len(names)} distinct "
        f"declarations overall: {all_counts}"
    )


if __name__ == "__main__":
    paths, new = sources()
    rows = outputs()
    controls(*rows[:3])
    tables(rows[3:10], rows[10:])
    build(paths)
    declarations(paths, new)
