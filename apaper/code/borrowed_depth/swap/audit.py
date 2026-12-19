"""Check the two saved deletion experiments and the four Lean entry points.

From the repository root: python3 -B -m apaper.code.borrowed_depth.swap.audit
No archived code or solver is run. Counts use fixed-label conventions.
"""

from hashlib import sha256
from itertools import permutations, product
import json
from math import factorial

from ..check_audit import AUDIT, CODE, THEORY, contents, record, require, snapshot
from ..minimum.audit import VERIFY as MINIMUM, digests
from ..permutation import audit as prior


HERE = record("swap")
VERIFY = HERE / "verify-01"
FIRST, SECOND = (HERE / f"attempt-{n:02d}" for n in (1, 2))
SRC = CODE / "swap"
TEST = THEORY / "Q1GroverTest/Swap.lean"
NS = "Q1Grover.Borrowed.Swap"
STRIPES = [f"six-{i:02d}" for i in range(16)]
TASKS = ["controls", "small", "five", *STRIPES, "summary"]


def sources():
    previous, _ = prior.sources()
    study = VERIFY / "source.tar.gz"
    new = set((THEORY / "Q1Grover/Swap").glob("*.lean")) | {TEST}
    require(len(new) == 8, "new Lean files")
    snapshot(study, new | {HERE / "protocol.md"})
    digests(
        VERIFY / "inputs.sha256",
        {
            AUDIT / "lean-source.tar.gz",
            MINIMUM / "source.tar.gz",
            prior.FIRST / "source.tar.gz",
            study,
        },
    )
    first, second = (p / "source.tar.gz" for p in (FIRST, SECOND))
    common = {study, prior.SECOND / "rows.jsonl"}
    digests(FIRST / "inputs.sha256", common | {first})
    digests(
        SECOND / "inputs.sha256",
        common | {first, second, FIRST / "workspace/summary.jsonl"},
    )
    code = {SRC / (item + ".py") for item in ("check", "solve", "small", "merge")}
    code.update({SRC / "run.sh", HERE / "protocol.md"})
    after = contents(second)
    expected = code | {HERE / "validation-protocol.md"}
    require(after.keys() == {str(p) for p in expected}, second)
    for p in expected:
        if p == SRC / "run.sh":
            # The live launcher now enforces serial, cgroup-limited stages.
            require(
                sha256(after[str(p)]).hexdigest()
                == "867050e141608ffc7607ee3e8b8b12468c66e797035ee5842583b9fa2623b1e9",
                p,
            )
        else:
            require(after[str(p)] == p.read_bytes(), p)
    before = contents(first)
    require(before.keys() == {str(p) for p in code}, first)
    changes = {p for p in code if after[str(p)] != before[str(p)]}
    require(changes == {SRC / f"{x}.py" for x in ("check", "small", "merge")}, changes)
    for name, split in (("check", "def search("), ("small", "def graph(")):
        path = SRC / (name + ".py")
        old, updated = (
            s.split(split.encode()) for s in (before[str(path)], path.read_bytes())
        )
        require(len(old) == len(updated) == 2 and old[1] == updated[1], path)
    print(
        "Deletion snapshots checked: solver, archived runner, search and graph loop unchanged"
    )
    return previous | new, new


def build(paths, new):
    modules = {".".join(p.relative_to(THEORY).with_suffix("").parts): p for p in paths}
    pending = [
        f"Q1GroverTest.{x}" for x in ("Borrowed", "Minimum", "Permutation", "Swap")
    ]
    reached = set()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        pending.extend(
            line.split()[1]
            for line in modules[name].read_text().splitlines()
            if line.startswith("import Q1Grover")
        )
    require(reached == modules.keys() and len(reached) == 192, reached ^ modules.keys())
    for label, jobs in (("workspace", 1395), ("lean", 1376)):
        require((VERIFY / f"{label}.exit").read_bytes() == b"0\n", label)
        lines = (VERIFY / f"{label}.log").read_text().splitlines()
        require(lines.pop() == f"Build completed successfully ({jobs} jobs).", label)
        if label == "lean":
            built = set()
            for line in lines:
                mark, job, action, name, _ = line.split(maxsplit=4)
                require(
                    mark == "✔" and job.endswith(f"/{jobs}]") and action == "Built",
                    line,
                )
                require(name not in built, name)
                built.add(name)
            require(built == reached, built ^ reached)
    print(f"Four entry points: {len(reached)} local modules in closure and clean build")
    claims = [
        "depends on axioms: [propext, Classical.choice, Quot.sound]",
        "depends on axioms: [propext, Quot.sound]",
        "depends on axioms: [propext]",
        "does not depend on any axioms",
    ]
    public, names, added = set(), set(), set()
    counts, delta = [0] * 4, [0] * 4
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
            cmd, kind, short = lines[i + 1].split()
            require(prefix == "/-- info: " and claim.endswith(" -/"), full)
            require((cmd, kind) == ("#print", "axioms") and full not in names, full)
            require(("." + full).endswith("." + short), full)
            index = claims.index(claim[1:-3])
            names.add(full)
            counts[index] += 1
            if path in new:
                require(path == TEST and full == NS + "." + short, full)
                added.add(full)
                delta[index] += 1
    require(public == added and delta == [26, 0, 0, 1], public ^ added)
    require(len(names) == 415 and counts == [363, 19, 19, 14], counts)
    print(
        f"{len(added)} public deletion theorems guarded; {len(names)} total: {counts}"
    )


def outputs():
    old = {}
    for attempt in (FIRST, SECOND):
        files = {}
        for task in TASKS:
            data = (attempt / f"workspace/{task}.jsonl").read_bytes()
            require(data.endswith(b"\n"), task)
            files[task + ".jsonl"] = data
            files[task + ".exit"] = b"0\n"
            files[task + ".stderr"] = b""
            if attempt == SECOND:
                common = data
                if task in ("controls", "summary"):
                    common = b"".join(data.splitlines(keepends=True)[:-1])
                require(common == old[task], ("shared output changed", task))
            old[task] = data
        expected = b"controls passed\n" + old["summary"] + b"completed\n"
        for mode in ("workspace", "replay"):
            require((attempt / (mode + ".exit")).read_bytes() == b"0\n", mode)
            require(not (attempt / (mode + ".stderr")).read_bytes(), mode)
            require((attempt / (mode + ".log")).read_bytes() == expected, mode)
            folder = attempt / mode
            require({p.name: p.read_bytes() for p in folder.iterdir()} == files, folder)
    print(
        "Two runs and two independent replays; 20 outputs per run, shared rows identical"
    )
    return {
        k: [json.loads(row) for row in data.splitlines()] for k, data in old.items()
    }


def controls(rows):
    tests, square, triangle, pair, extra = rows
    require(
        tests["rejected"] == 34 and tests["greedy"] == [True, False, False, True], tests
    )
    require(tests["temporal"] == [True, False], tests)
    word, fee, count = tests["priced"]
    require((fee, count) == (0, 20) and prior.matrix(2, word) == [2, 1], tests)
    require(word == [[], [], [[1, 0]], [[0, 1]], [[1, 0]]], word)
    require(prior.matrix(5, tests["two"]) == [2, 1, 8, 4, 16], tests)
    require(extra == dict(serial_lengths=[3, 4, 4, 4], matching_rejections=4), extra)
    for row, label, p, edges in (
        (
            square,
            "square",
            [1, 0, 3, 2],
            {(i, j) for i in range(4) for j in range(4) if i // 2 != j // 2},
        ),
        (triangle, "triangle", [1, 0, 2], {(0, 1), (1, 2), (2, 0)}),
        (pair, "pair", [1, 0], {(0, 1)}),
    ):
        # Rebuild the ball in row-mask coordinates using subsets of edges.
        layers = []
        for bits in product((0, 1), repeat=len(edges)):
            layer = [e for e, on in zip(sorted(edges), bits, strict=True) if on]
            if len({v for e in layer for v in e}) == 2 * len(layer):
                layers.append(layer)
        n = len(p)
        goal = tuple(1 << i for i in p)
        current = {tuple(1 << i for i in range(n))}
        sizes = [1]
        first = None
        for d in range(1, 7):
            following = set()
            for m in current:
                for layer in layers:
                    s = list(m)
                    for i, j in layer:
                        s[j] ^= m[i]
                    following.add(tuple(s))
            current = following
            sizes.append(len(current))
            if goal in current and first is None:
                first = d
        require(row["boundary"] == label and row["p"] == p, label)
        require(row["layers"] == len(layers) and row["reachable"] == sizes, label)
        require(row["first"] == first == (None if label == "pair" else 6), label)
        if first is None:
            require(row["word"] is None and sizes[-1] == sizes[-2], row)
        else:
            require(all(tuple(g) in edges for layer in row["word"] for g in layer), row)
            require(
                len(row["word"]) == first
                and prior.matrix(n, row["word"]) == list(goal),
                row,
            )
    print(
        "34 invalid inputs and 4 isolated conflicts; square/triangle/pair: 6/6/unreachable"
    )


def labels(n):
    return [
        p for p in permutations(range(n)) if all(p[j] == i for i, j in enumerate(p))
    ]


def pairs(p):
    return [(i, j) for i, j in enumerate(p) if i < j]


def census(data, previous):
    rows = data["summary"][:-1]
    refs = {}
    for n, (row, prev) in enumerate(zip(rows, previous, strict=True)):
        for key in ("width", "layers", "two", "column_sets", "tested", "joined"):
            require(row[key] == prev[key], (n, key))
        require(row["width"] == n and row["ordered"] == row["layers"] ** 2, n)
        if n < 5:
            stripes = [s for s in data["small"] if s.get("width") == n and "shard" in s]
        else:
            names = ["five"] if n == 5 else STRIPES
            require(all(len(data[name]) == 1 for name in names), n)
            stripes = [data[name][0] for name in names]
        parts = 16 if n == 6 else 1
        require(len(stripes) == parts, n)
        tables = {}
        for j, part in enumerate(stripes):
            require((part["parts"], part["shard"]) == (parts, j), (n, j))
            for key in ("width", "layers", "two", "ordered", "column_sets"):
                require(part[key] == row[key], (n, j, key))
            require(
                part["tested"] == row["layers"] * len(range(j, row["two"], parts)), j
            )
            require(
                0 < part["joined"] <= part["words"]
                and part["inputs"] == part["words"] << n,
                j,
            )
            keys = [tuple(p) for p, _ in part["targets"]]
            require(keys == sorted(set(keys)), (n, j))
            total = 0
            for p, hist in part["targets"]:
                table = tables.setdefault(tuple(p), {})
                bins = [(g, m) for g, m, _ in hist]
                require(bins and bins == sorted(set(bins)), p)
                for g, m, count in hist:
                    require(count > 0 and 0 <= g <= 5 * (n // 2), (g, m, count))
                    table[g, m] = table.get((g, m), 0) + count
                    total += count
            require(total == part["words"], (n, j))
        for key in ("tested", "joined", "words", "inputs"):
            require(sum(s[key] for s in stripes) == row[key], (n, key))
        require(set(tables) == set(labels(n)) and len(tables) == row["permutations"], n)
        by_gates = [[0] * (5 * (n // 2) + 1) for _ in range(n // 2 + 1)]
        minimal = unique = choices = 0
        for p, table in tables.items():
            r = len(pairs(p))
            require(refs.setdefault((n, r), table) == table, p)
            require(min(g for g, m in table) == 3 * r and table[3 * r, 1] == 20**r, p)
            minimal += 20**r
            for (g, m), count in table.items():
                require(m in [3**s for s in range(r + 1)] and (g != 3 * r or m == 1), p)
                by_gates[r][g] += count
                unique += count if m == 1 else 0
                choices += m * count
        require(
            by_gates == row["by_gates"] and sum(map(sum, by_gates)) == row["words"], n
        )
        require(
            (row["minimal"], row["unique"], row["choices"])
            == (minimal, unique, choices),
            n,
        )
        require(
            row["max_choices"]
            == max(m for h in tables.values() for g, m in h)
            == 3 ** (n // 2),
            n,
        )
    # A specified set of s full pairs contributes five gates and ten alternative
    # words per pair. Check every histogram bin, including the empty ones.
    checked = 0
    for (n, r), table in refs.items():
        for s in range(1, r + 1):
            scale = factorial(r) // (factorial(s) * factorial(r - s)) * 10**s
            smaller = refs[n - 2 * s, r - s]
            for g in range(5 * (n // 2) + 1):
                expected = scale * smaller.get((g - 5 * s, 1), 0)
                require(table.get((g, 3**s), 0) == expected, (n, r, s, g))
                checked += 1
    for key in ("permutations", "words", "inputs", "minimal", "unique", "choices"):
        print(f"{key}: {sum(row[key] for row in rows)}")
    print(f"All seven prior matrix counts matched; {checked} stripping identities")
    return rows


def local(i, j):
    """All two-wire three-gate solutions by direct action, with permission masks."""
    out = []
    for code in product((0, 1, 2), repeat=5):
        if code.count(0) != 2:
            continue
        x, y = 1, 2
        mask = cost = 0
        for t, gate in enumerate(code):
            if not gate:
                continue
            mask |= 1 << (2 * t + gate - 1)
            if gate == 1:
                a, b = i, j
                y ^= x
            else:
                a, b = j, i
                x ^= y
            cost += (3 * t + 5 * a + 7 * b + 2 * a * b + 1) % 11
        if (x, y) == (2, 1):
            out.append((mask, cost))
    require(len(out) == 20, (i, j))
    return out


def temporal(i, j):
    solutions = local(i, j)
    yes = fee = count = 0
    for mask in range(1024):
        available = [v for bits, v in solutions if bits & mask == bits]
        if available:
            yes += 1
            fee += min(available)
            count += len(available)
    return yes, fee, count


def small(data, summary):
    direct = [r for r in data["small"] if "direct" in r]
    require(len(data["small"]) == 19 and len(direct) == 5, "small observations")
    for n, d in enumerate(direct):
        row = summary[n]
        require(n == d["direct"] and d["scanned"] == row["layers"] ** 5, n)
        require(d["hits"] == d["weighted"] == row["words"], n)
        subsets = sum(c << g for h in row["by_gates"] for g, c in enumerate(h))
        require(d["subsets"] == subsets and d["minimal"] == row["minimal"], n)
        require(d["correct_subsets"] == [1, 1, 261, 2581, 394921][n], n)
    expected = []
    for n in range(5):
        bits = n * (n - 1)
        yes = fee = count = 0
        for p in labels(n):
            req = pairs(p)
            graphs = 1 << (bits - 2 * len(req))
            yes += graphs
            fee += graphs * sum(min(v for m, v in local(i, j)) for i, j in req)
            count += graphs * 20 ** len(req)
        expected.append(
            dict(
                graph="static",
                width=n,
                bits=bits,
                target=None,
                queries=factorial(n) << bits,
                yes=yes,
                cost=fee,
                minimal=count,
            )
        )
        if n >= 2:
            a, b, c = temporal(0, 1)
            expected.append(
                dict(
                    graph="temporal",
                    width=n,
                    bits=10,
                    target=[1, 0, *range(2, n)],
                    queries=1024,
                    yes=a,
                    cost=b,
                    minimal=c,
                )
            )
            if n == 4:
                x, y, z = temporal(2, 3)
                expected.append(
                    dict(
                        graph="temporal",
                        width=4,
                        bits=20,
                        target=[1, 0, 3, 2],
                        queries=1 << 20,
                        yes=a * x,
                        cost=a * y + b * x,
                        minimal=c * z,
                    )
                )
    graphs = [r for r in data["small"] if "graph" in r]
    require(graphs == expected, "graph predictions")
    extra = dict(
        weighted_checks=[r["hits"] for r in direct],
        graph_checks=[r["queries"] for r in graphs],
        rejected_records=40,
    )
    require(data["summary"][-1] == extra, extra)
    for key in ("scanned", "hits", "subsets", "correct_subsets"):
        print(f"{key}: {sum(r[key] for r in direct)}")
    for mode in ("static", "temporal"):
        part = [r for r in graphs if r["graph"] == mode]
        print(
            mode,
            {k: sum(r[k] for r in part) for k in ("queries", "yes", "cost", "minimal")},
        )


if __name__ == "__main__":
    paths, added = sources()
    build(paths, added)
    previous = prior.outputs()
    prior.tables(previous[3:10], previous[10:])
    data = outputs()
    controls(data["controls"])
    summary = census(data, previous[3:10])
    small(data, summary)
