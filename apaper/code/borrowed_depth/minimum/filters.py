"""Check compressed site encodings and progressively relaxed outside masks."""

import json
from pathlib import Path
import sys

from projection import (
    DATA,
    UNIT,
    check,
    dual,
    inputs,
    log,
    observe,
    pairs,
    patterns,
    step,
    unused,
)


def classify(state, p):
    l, u, paths = p
    after = step(state[0], l), step(state[1], dual(l))
    board, known = observe(state, p)
    port = [0] * 4
    for i, j in u:
        port[i], port[j] = -j - 1, i + 1
    for i, j, t in paths:
        port[j] = (i + 1) * (1 - 2 * t)
    free = set(unused(l))
    used, fixed, internal = set(), set(), set()
    for j, code in enumerate(port):
        if not code:
            continue
        t, i = int(code < 0), abs(code) - 1
        check(board[t][j] == after[t][j] ^ after[t][i], j, p)
        if port[i] == (j + 1) * (2 * t - 1):
            internal.add(j)
            if i not in free or j not in free:
                fixed.add(j)
        else:
            check((i, j, t) in paths and i in free - used, port, p)
            used.add(i)
    wide, tight, relaxed = [set(), set()], [set(), set()], [set(), set()]
    for t, rows in enumerate(after):
        unspent = {rows[i] for i in free - used}
        for out, choices in (
            (wide, set(rows)),
            (tight, {rows[i] for i in DATA if i not in internal}),
            (relaxed, {rows[i] for i in DATA if i not in fixed}),
        ):
            out[t].update(choices)
            out[t].update(rows[i] for i in free)
            out[t].update(x ^ y for x in unspent for y in unspent | choices)
        check(known[t] <= {0} | relaxed[t] <= {0} | wide[t], rows, p)
    return (l, tuple(port)), (board, (wide, tight, relaxed))


def book(state):
    result = {}
    for p in patterns():
        key, value = classify(state, p)
        check(result.setdefault(key, value) == value, key)
    return list(result.values())


def supports(a, b):
    x, y = a[0], b[0]
    tests = [1] * 6
    for t in (0, 1):
        for i in DATA:
            delta = x[t][i] ^ y[t][i]
            if not delta:
                continue
            direct = any(
                i != j
                and x[t][j] == delta == y[t][j]
                and x[1 - t][i] == x[1 - t][j] ^ y[1 - t][j]
                for j in DATA
            )
            if direct:
                continue
            for k in range(3):
                if any(delta not in z[1][k][t] for z in (a, b)):
                    tests[2 * k + 1] = 0
                    if any(
                        delta not in z[0][t] and delta not in z[1][k][t] for z in (a, b)
                    ):
                        tests[2 * k] = 0
    return tests


def main(records, previous):
    left = book((UNIT, UNIT))
    cases = [r for r in records if r.get("n") == 4 and "rows" in r]
    check(len(cases) == len(previous) - 1 == 8, "coverage")
    for r, old in zip(cases, previous[1:]):
        right = book(inputs(tuple(r["rows"]), r["witness"]))
        counts, candidate = [0] * 6, 0
        for i, j in pairs(left, right):
            candidate += 1
            counts = [x + y for x, y in zip(counts, supports(left[i], right[j]))]
        check(r["rows"] == old["rows"] and candidate <= old["unchanged"], r)
        log(rows=r["rows"], codes=len(left), candidates=candidate, counts=counts)


if __name__ == "__main__":
    main(
        *(
            [json.loads(x) for x in Path(p).read_text().splitlines()]
            for p in sys.argv[1:]
        )
    )
