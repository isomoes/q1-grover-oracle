"""Check stripe coverage and combine the saved counts in a fixed order."""

from itertools import permutations
import json
from math import factorial
from pathlib import Path
import sys

from check import SHARDS, emit, require


def read(out, name):
    return [json.loads(s) for s in (out / f"{name}.jsonl").read_text().splitlines()]


def coverage(rows):
    """Require every small direct and graph comparison, in its recorded order."""
    require(len(rows) == 19, "small row count", len(rows))
    position = 0
    for n in range(5):
        scan, direct = rows[position : position + 2]
        position += 2
        require(scan["width"] == direct["direct"] == n, n)
        require(direct["scanned"] == scan["layers"] ** 5, n)
        require(direct["hits"] == direct["weighted"] == scan["words"], n)
        subsets = minimal = 0
        for p, histogram in scan["targets"]:
            least = 3 * sum(i < j for i, j in enumerate(p))
            for g, k, count in histogram:
                subsets += count << g
                if g == least:
                    minimal += count
        require((subsets, minimal) == (direct["subsets"], direct["minimal"]), n)
        require(scan["words"] <= direct["correct_subsets"] <= subsets, n)
        targets = [(None, n * (n - 1))]
        if n >= 2:
            targets.append(([1, 0, *range(2, n)], 10))
        if n == 4:
            targets.append(([1, 0, 3, 2], 20))
        for target, bits in targets:
            row = rows[position]
            position += 1
            mode = "static" if target is None else "temporal"
            require(row["graph"] == mode and row["width"] == n, n, row)
            require(row["target"] == target and row["bits"] == bits, n, row)
            require(
                row["queries"] == (factorial(n) if target is None else 1) << bits, row
            )
            require(0 < row["yes"] <= min(row["queries"], row["minimal"]), row)
            require(0 <= row["cost"] <= 100 * row["yes"], row)
    require(position == len(rows), position)


def faults(rows):
    """A missing group or a change in its scope must invalidate the record."""
    cases = []
    for i, row in enumerate(rows):
        cases.append(rows[:i] + rows[i + 1 :])
        cases.append(rows[:i] + [row] + rows[i:])
    cases.append(rows[:-1] + [dict(rows[-1], target=[1, 0, 2, 3])])
    cases.append(rows[:-1] + [dict(rows[-1], queries=1)])
    for i, case in enumerate(cases):
        try:
            coverage(case)
        except ValueError:
            continue
        raise ValueError(("accepted invalid small record", i))
    return len(cases)


def combine(n, rows):
    parts = SHARDS if n == 6 else 1
    require(len(rows) == parts, n, parts)
    totals = {}
    common = "layers", "two", "ordered", "column_sets"
    fixed = {k: rows[0][k] for k in common}
    fields = "tested", "joined", "words", "inputs"
    for index, row in enumerate(rows):
        require((row["width"], row["shard"], row["parts"]) == (n, index, parts), n)
        require(all(fixed[k] == row[k] for k in common), n)
        groups = len(range(index, fixed["two"], parts))
        require(row["tested"] == groups * fixed["layers"], n, index)
        require(
            0 < row["joined"] <= row["words"] and row["inputs"] == row["words"] << n, n
        )
        words = 0
        for key, histogram in row["targets"]:
            table = totals.setdefault(tuple(key), {})
            for g, k, count in histogram:
                require(0 <= g <= 5 * (n // 2) and k >= 1 and count > 0, n, g, k, count)
                table[g, k] = table.get((g, k), 0) + count
                words += count
        require(words == row["words"], n, words)
    numbers = {k: sum(r[k] for r in rows) for k in fields}
    require(numbers["tested"] == fixed["two"] * fixed["layers"], n)
    require(fixed["ordered"] == fixed["layers"] ** 2, n)
    histogram = [[0] * (5 * (n // 2) + 1) for _ in range(n // 2 + 1)]
    expected = {
        p for p in permutations(range(n)) if all(p[j] == i for i, j in enumerate(p))
    }
    require(totals.keys() == expected, n, totals.keys() ^ expected)
    # A relabeling preserves the number of schedules and available extractions.
    reference = {}
    for p, table in totals.items():
        swaps = sum(i < j for i, j in enumerate(p))
        require(reference.setdefault(swaps, table) == table, p)
        require(min(g for g, k in table) == 3 * swaps, p)
        require(table[3 * swaps, 1] == 20**swaps, p)
        for (g, k), count in table.items():
            require(g != 3 * swaps or k == 1, p, g, k)
            histogram[swaps][g] += count
    unique = sum(c for h in totals.values() for (g, k), c in h.items() if k == 1)
    choices = sum(k * c for h in totals.values() for (g, k), c in h.items())
    minimal = sum(line[3 * r] for r, line in enumerate(histogram))
    require(sum(map(sum, histogram)) == numbers["words"], n)
    emit(
        width=n,
        **fixed,
        **numbers,
        permutations=len(totals),
        by_gates=histogram,
        minimal=minimal,
        unique=unique,
        choices=choices,
        max_choices=max(k for h in totals.values() for g, k in h),
    )


if __name__ == "__main__":
    out = Path(sys.argv[1])
    small = read(out, "small")
    coverage(small)
    rejected = faults(small)
    for n in range(5):
        combine(n, [s for s in small if "shard" in s and s["width"] == n])
    combine(5, read(out, "five"))
    combine(6, [r for i in range(SHARDS) for r in read(out, f"six-{i:02d}")])
    emit(
        weighted_checks=[row["weighted"] for row in small if "direct" in row],
        graph_checks=[row["queries"] for row in small if "graph" in row],
        rejected_records=rejected,
    )
