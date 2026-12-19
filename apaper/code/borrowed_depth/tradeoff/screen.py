"""Plan the finite four-layer certificates. No search result is trusted by Lean.

Every register position is present, including the identity position at n=9.
An inner partner is always a real position and must perform the reciprocal
operation. Report endpoint lower bounds after each round of this test.
"""

import json
from pathlib import Path

from profiles import board, meet
from propagate import opposite
from refine import matchings, pairs_at, row
from width import apply, dual, replay, report, require, unit


ROOT = Path("apaper/result/2026-12-18-borrowed-tradeoff")
PARTS = (9, 18, 21, 23, 25)
LIMIT = 100_000


def cases():
    for part in PARTS:
        source = ROOT / f"attempt-01/workspace/part-{part:02d}.jsonl"
        (item,) = (
            r
            for r in map(json.loads, source.read_bytes().splitlines())
            if "candidate" in r
        )
        require(item["cap"] == 15 and item["serial"] % 32 == part, part)
        for n, key in ((8, "pure"), (9, "four")):
            word = item[key]
            require(len(word) == 4 and sum(map(len, word)) == 24 - n, word)
            m = tuple(item["matrix"]) + unit(n)[8:]
            require(apply(n, word) == m, item)
            replay(m, 0, word)
            yield part, n, word


def profile(n, layer):
    codes = [0] * n
    for i, j in layer:
        codes[i], codes[j] = -j - 1, i + 1
    return tuple(codes)


def domains(start, end, witness):
    n = len(start)
    left = right = [{s for s in range(-n, n + 1) if abs(s) != i + 1} for i in range(n)]
    rounds = []
    while True:
        choices = [sorted(pairs_at(start, end, i, left, right)) for i in range(n)]
        for i, pairs in enumerate(choices):
            require((witness[0][i], witness[-1][i]) in pairs, i, pairs)
        a = [{s for s, _ in pairs} for pairs in choices]
        b = [{t for _, t in pairs} for pairs in choices]
        if (a, b) == (left, right):
            return rounds, left, right, choices
        rounds.append([list(map(sorted, a)), list(map(sorted, b))])
        left, right = a, b


def local(a, b, l, r, levels, check):
    n = len(l)
    options = []
    for j in range(n):
        codes = [s for s in range(-n, n + 1) if abs(s) != j + 1]
        values = {row(b, j, s): s for s in codes}
        # The two components each have linearly independent nonzero rows.
        require(len(values) == len(codes), "dependent")
        options.append([(s, values[x]) for s in codes if (x := row(a, j, s)) in values])
    base = sum(bool(s) for s in l + r)
    for d in range(len(levels)):
        if check:
            _, u, v, _ = check
            require(all((u[j], v[j]) in options[j] for j in range(n)), options)
        if not all(options):
            return
        cost = base + sum(min(bool(x) + bool(y) for x, y in p) for p in options)
        levels[d].append(cost)
        options = [
            [
                p
                for p in pairs
                if all(
                    not c or any(t[k] == opposite(j, c) for t in options[abs(c) - 1])
                    for k, c in enumerate(p)
                )
            ]
            for j, pairs in enumerate(options)
        ]


def screen(n, word):
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(apply(n, word), dual(n, word), strict=True))
    witness = tuple(profile(n, l) for l in word)
    changes, left, right, choices = domains(start, end, witness)
    lcount, rcount = (sum(1 for _ in matchings(d)) for d in (left, right))
    levels = [[] for _ in range(5)]
    results = dict(
        rounds=len(changes), outer=[lcount, rcount], choices=[len(p) for p in choices]
    )
    count = hits = 0
    seen = False
    for l in matchings(left):
        a = board(start, l)
        allowed = [
            [t for s, t in pairs if s == l[i]] for i, pairs in enumerate(choices)
        ]
        for r in matchings(allowed):
            count += 1
            if count > LIMIT:
                return dict(results, over=LIMIT)
            b = board(end, r)
            if not meet(a, b):
                continue
            hits += 1
            check = witness if l == witness[0] and r == witness[-1] else None
            seen |= bool(check)
            local(a[0], b[0], l, r, levels, check)
    require(seen and all(levels), "original lost")
    return dict(
        results,
        pairs=count,
        meets=hits,
        surviving=list(map(len, levels)),
        lower=list(map(min, levels)),
    )


def main():
    gate = ((0, 1),)
    for n, word, expect in [
        (1, ((),) * 4, 0),
        (2, (gate, (), (), ()), 2),
        (2, (gate, gate, (), ()), 0),
    ]:
        result = screen(n, word)
        require(result["lower"][-1] == expect, word, result)
        report(control=word, expected=expect, **result)
    for part, n, word in cases():
        report(
            part=part,
            n=n,
            rows=apply(n, word),
            dual=dual(n, word),
            cost=sum(map(len, word)),
            **screen(n, word),
        )


if __name__ == "__main__":
    main()
