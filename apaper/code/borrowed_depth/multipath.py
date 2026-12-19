"""Profile and check necessary paths when the outer matchings are not unique."""

from itertools import product
import json

from profiles import board, meet
from refine import inner, matchings, pairs_at
from regional import ROOT
from spectrum import paired
from width import actual, apply, assignments, dual, replay, report, require, unit


def profile(sample):
    n, index = sample["n"], sample["index"]
    data, word = sample["data"], sample["borrowed"]
    m, h = apply(n, data), dual(n, data)
    require(list(m) == sample["rows"] and list(h) == sample["dual"], "masks")
    replay(m, 2, word)
    start, end = list(zip(unit(n), unit(n))), list(zip(m, h))
    front = back = [{s for s in range(-n, n + 1) if abs(s) != j + 1} for j in range(n)]
    rounds = []
    for _ in range(20):
        pairs = [set(pairs_at(start, end, j, front, back)) for j in range(n)]
        f = [{s for s, _ in p} for p in pairs]
        g = [{t for _, t in p} for p in pairs]
        if (f, g) == (front, back):
            break
        front, back = f, g
        rounds.append([list(map(sorted, f)), list(map(sorted, g))])
    else:
        raise ValueError("not stable")
    left = [(l, board(start, l)) for l in matchings(front)]
    right = [(r, board(end, r)) for r in matchings(back)]
    require(len(left) * len(right) <= 10**6, "budget")
    compatible, viable, solutions = 0, [], []
    for (l, a), (r, b) in product(left, right):
        support = all(st in p for st, p in zip(zip(l, r), pairs, strict=True))
        compatible += int(support)
        if meet(a, b):
            require(support, "weak filter")
            viable.append((l, r, a[0], b[0]))
            for u, v in assignments(inner(start, end, l, r)[1]):
                solutions.append((l, r, u, v))

    def includes(schedule):
        (l, u), (r, v) = (
            actual([tuple(g) for g in first], second, n)
            for first, second in (schedule[:2], schedule[:1:-1])
        )
        return any(
            (l, u) == (local(x), a) and (r, v) == (local(y), b)
            for x, y, a, b in solutions
        )

    def local(codes):
        return tuple(sorted((v - 1, j) for j, v in enumerate(codes) if v > 0))

    require(includes(word), "lost witness")
    counts = {}
    for _, _, u, v in solutions:
        x, y = (sum(abs(t) > n for t in row) for row in (u, v))
        label = f"{x},{y}"
        counts[label] = counts.get(label, 0) + 1
    if sample["complete"]:
        require(counts == sample["paths"], "histogram")
    else:
        require(includes(sample["smaller"]), "lost smaller")

    trials = []
    for depth in range(4):
        alive = []
        for l, r, a, b in viable:
            dom = [paired(depth, a, b, l, r, j) for j in range(n)]
            if all(dom):
                ok = bool(
                    l[4]
                    and l[5]
                    and r[4]
                    and r[5]
                    and dom[:4] == [[(-5, -3)], [(-6, -4)], [(1, 6)], [(2, 5)]]
                )
                alive.append(dict(l=l, r=r, forced=ok, dom=dom))
        present = {(item["l"], item["r"]) for item in alive}
        require(all((l, r) in present for l, r, _, _ in solutions), "lost outer")
        forced = all(item["forced"] for item in alive)
        require(sample["complete"] or not forced, "negative control")
        if n == 8:
            require(len(alive) == 1 and forced, "positive control")
        trials.append(dict(depth=depth, forced=forced, alive=alive))
    return dict(
        case=index,
        n=n,
        rows=m,
        dual=h,
        borrowed=word,
        rounds=rounds,
        matchings=[len(left), len(right)],
        compatible=compatible,
        meet=len(viable),
        solutions=solutions,
        histogram=counts,
        trials=trials,
    )


if __name__ == "__main__":
    with open(ROOT + "revisit-02.jsonl") as stream:
        items = {r["index"]: r for r in map(json.loads, stream) if r.get("index")}
    for case in (1, 3, 5, 2, 4):
        report(**profile(items[case]))
