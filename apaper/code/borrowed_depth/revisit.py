"""Independent replay of small two-relay candidates; borrowed-pair, round four."""

import json

from profiles import witnesses
from regional import ROOT, solve
from small_width import test
from spectrum import check
from width import Cut, actual, apply, assignments, controls as five, dual, labels
from width import replay, report, require, unit


def controls(cut):
    n = cut.n
    report(ready=n)
    blank = ((), (0,) * n)
    require(next(cut.meet(unit(n), unit(n))) == (blank, blank), "identity")
    gate = ((0, 1),)
    m, h = apply(n, (gate,)), dual(n, (gate,))
    expected = ((), (-2, 1) + (0,) * (n - 2))
    require(actual((), gate, n) == expected, "gate")
    for (l, u), (r, v) in ((expected, blank), next(cut.meet(m, h))):
        pairs = []
        for a, b, x, y in zip(
            labels(unit(n), unit(n), l), labels(m, h, r), u, v, strict=True
        ):
            require(any(x in a[t] and y in b.get(t, ()) for t in a), "control cut")
            pairs.append(((x, y),))
        require(list(assignments(pairs)) == [(u, v)], "control assignments")
    report(n=n, controls="passed", layers=len(cut.layers))


def candidates():
    with open(ROOT + "regional-both.jsonl") as f:
        (item,) = (row for row in map(json.loads, f) if row.get("index") == 13)
    yield 8, tuple(tuple(map(tuple, layer)) for layer in item["data"])
    with open(ROOT + "ports.jsonl") as f:
        row = json.loads(f.readlines()[32])
    l, r = (tuple(map(tuple, row[key])) for key in ("l", "r"))
    require(l == ((4, 5),) and r == ((1, 0), (5, 4)), "base")
    for x, y in ((6, 7), (7, 6)):
        for h in ((y, 8), (8, x)):
            yield (
                9,
                (
                    l + ((2, 6), (3, 7)),
                    ((0, 4), (1, 5), (x, y)),
                    ((0, 2), (1, 3)),
                    ((5, 2), (4, 3), h),
                    r,
                ),
            )


if __name__ == "__main__":
    five()
    cut = Cut(8)
    controls(cut)
    _, data, word = next(w for w in witnesses() if w[0] == 8)
    require(test(cut, 2, 0, data, word), "eight")
    for i, (n, data) in enumerate(candidates(), 1):
        if n != cut.n:
            cut = Cut(n)
            controls(cut)
        l, u, e, v, r = data
        require(e == ((0, 2), (1, 3)), "endpoints")
        put, send = ((0, n), (1, n + 1)), ((n, 2), (n + 1, 3))
        word = l + put, u + send, v + put, r + send
        cap = sum(map(len, word))
        require(cap == 19, "gates")
        answer = solve(n + 1, data, cap)
        if answer is not None:
            replay(apply(n, data), 1, answer)
        report(case=i, cap=cap, regional=answer)
        candidate = test(cut, 2, i, data, word)
        if candidate:
            require(answer is None, "inconsistent lower", i)
            report(case=i, certificate=check(n, (l, u, v, r)))
        else:
            report(case=i, review_cap=answer is None)
