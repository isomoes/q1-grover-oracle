"""Follow-up to width.py: exact six-wire resynthesis and three relays."""

from itertools import product
import json
import sys

from width import Cut, apply, controls, cycle, dual, replay, report, require, unit


def expand(side, n):
    """Realize one projected half with one fresh wire, or with none."""
    outer, actions = side
    first = list(outer)
    second = []
    for j, code in enumerate(actions):
        if 0 < code <= n:
            second.append((code - 1, j))
        if code > n:
            first.append((code - n - 1, n))
            second.append((n, j))
        if code < -n:
            first.append((n, -code - n - 1))
            second.append((j, n))
    return tuple(first), tuple(second)


def best(cut, data, borrowed):
    n = cut.n
    m = apply(n, data)
    require(apply(n + 2, borrowed) == m + unit(n + 2)[n:], "construction", m)
    cost, word = 2, borrowed
    count = 0
    for p, q in cut.meet(m, dual(n, data)):
        count += 1
        a, b = (sum(abs(c) > n for c in actions) for _, actions in (p, q))
        if a == b and a < cost:
            trial = expand(p, n) + expand(q, n)[::-1]
            if apply(n + a, trial) == m + unit(n + a)[n:]:
                cost, word = a, trial
                if not cost:
                    break
    require(count, "no compatible choice")
    replay(m, cost, word)
    return dict(rows=m, minimum=cost, circuit=word, pairs_checked=count)


def six(path):
    cut = Cut(6)
    with open(path) as source:
        records = list(map(json.loads, source))
    require(records[0]["controls"] == "passed" and len(records) == 145, "records")
    counts = [0, 0, 0]
    for i, row in enumerate(records[1:], 1):
        l, r = (tuple(map(tuple, row[name])) for name in ("L", "R"))
        data, borrowed = cycle(2, l, r)
        result = best(cut, data, borrowed)
        require(i == row["index"] and list(result["rows"]) == row["rows"], "rows")
        counts[result["minimum"]] += 1
        report(index=i, **result)
    report(by_minimum=counts)


def shifted(r, a, b):
    l = tuple((r + (i + a) % r, 2 * r + i) for i in range(r))
    last = tuple((2 * r + i, (i - b) % r) for i in range(r))
    return cycle(r, l, last)


def nine():
    cut = Cut(9)
    for a, b in product((2, 1, 0), repeat=2):
        result = cut.check(3, *shifted(3, a, b))
        report(a=a, b=b, **result)
        if result["forced"]:
            break


if __name__ == "__main__":
    controls()
    if sys.argv[1] == "six":
        six(sys.argv[2])
    elif sys.argv[1] == "nine":
        nine()
    else:
        raise ValueError("expected six PATH or nine")
