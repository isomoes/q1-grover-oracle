"""Twelve-wire follow-up: distinguish outer pairs from full local solutions."""

from itertools import islice, permutations, product

from propagate import expected
from refine import inner, matchings, pairs_at
from width import apply, assignments, cycle, dual, replay, report, require, unit


def candidates(r):
    order = [(3, 0), (3, 1), (2, 2), (2, 0), (3, 2), (2, 1)]
    seen = set()
    for a, b in order + list(product(range(r), repeat=2)):
        left = tuple((i + a) % r for i in range(r))
        right = tuple((i - b) % r for i in range(r))
        if (left, right) not in seen:
            seen.add((left, right))
            yield left, right, (a, b)
    for left, right in product(permutations(range(r)), repeat=2):
        if any(left[i] == i or right[i] == (i + 1) % r for i in range(r)):
            continue
        if (left, right) not in seen:
            yield left, right, None


def probe(n, data, word):
    start = list(zip(unit(n), unit(n), strict=True))
    m, h = apply(n, data), dual(n, data)
    end = list(zip(m, h, strict=True))
    p = expected(n, *word[:2])
    q = expected(n, *word[:1:-1])
    witness = tuple(
        zip(*[(a, b, u, v) for (a, u, _), (b, v, _) in zip(p, q, strict=True)])
    )
    front = back = [{s for s in range(-n, n + 1) if abs(s) != j + 1} for j in range(n)]
    rounds = []
    for _ in range(20):
        pairs = [list(pairs_at(start, end, j, front, back)) for j in range(n)]
        require(all((p[j][0], q[j][0]) in pairs[j] for j in range(n)), "outer lost")
        a = [{s for s, _ in items} for items in pairs]
        b = [{t for _, t in items} for items in pairs]
        rounds.append(dict(left=list(map(sorted, a)), right=list(map(sorted, b))))
        if (a, b) == (front, back):
            break
        front, back = a, b
    left, right = (list(islice(matchings(d), 1001)) for d in (front, back))
    summary = dict(rows=m, dual=h, matchings=[len(left), len(right)])
    if max(len(left), len(right)) > 1000:
        return dict(summary, complete=False, forced=False)
    found, solutions = [], []
    for l, last in product(left, right):
        if not all((s, t) in x for s, t, x in zip(l, last, pairs, strict=True)):
            continue
        if not all(
            list(pairs_at(start, end, j, [{s} for s in l], [{t} for t in last]))
            for j in range(n)
        ):
            continue
        sizes, dom = inner(start, end, l, last)
        found.append(dict(left=l, right=last, inner=sizes, remaining=dom))
        for u, v in assignments(dom):
            solutions.append((l, last, u, v))
            if len(solutions) > 1000:
                return dict(summary, complete=False, forced=False)
    require(witness in solutions, "witness lost", witness)
    return dict(
        summary,
        complete=True,
        forced=solutions == [witness],
        rounds=rounds,
        outer=found,
        solutions=solutions,
    )


def direct(n, m, solution):
    if any(abs(c) > n for a in solution for c in a):
        return None
    l, last, u, v = solution
    word = tuple(
        tuple((c - 1, j) for j, c in enumerate(a) if c > 0) for a in (l, u, v, last)
    )
    require(apply(n, word) == m, "direct candidate")
    replay(m, 0, word)
    return word


def search():
    r, n = 4, 12
    for index, (left, right, shifts) in enumerate(candidates(r), 1):
        l = tuple((r + a, 2 * r + i) for i, a in enumerate(left))
        last = tuple((2 * r + i, b) for i, b in enumerate(right))
        data, word = cycle(r, l, last)
        result = probe(n, data, word)
        m = result["rows"]
        require(apply(n + r, word) == m + unit(n + r)[n:], "construction")
        if index == 1:
            require(len(result["outer"]) == 3, "first probe")
        if result["forced"] or index == 1:
            replay(m, 0, data)
            replay(m, r, word)
        trial = next(
            (d for s in result.get("solutions", []) if (d := direct(n, m, s))), None
        )
        report(
            index=index,
            left=left,
            right=right,
            shifts=shifts,
            data=data,
            borrowed=word,
            direct=trial,
            **result,
        )
        if result["forced"]:
            break


if __name__ == "__main__":
    search()
