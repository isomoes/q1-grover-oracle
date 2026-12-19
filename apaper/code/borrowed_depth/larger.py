"""Check whether the nine-wire outer-profile certificate scales to r=4,5."""

import sys

from propagate import expected
from refine import inner, refine
from saturated import shifted
from width import apply, dual, replay, report, require, unit


def audit(r):
    n = 3 * r
    data, word = shifted(r, r - 1, 0)
    m = apply(n, data)
    h = dual(n, data)
    require(apply(4 * r, word) == m + unit(4 * r)[n:], "upper bound")
    require(list(map(len, data)) == [r] * 5, "five")
    require(list(map(len, word)) == [2 * r] * 4, "four")
    replay(m, 0, data)
    replay(m, r, word)
    report(r=r, rows=m, dual=h, data=data, borrowed=word)

    # refine fails if the outer layers are not uniquely determined.
    refine(n, data, word)
    p, q = expected(n, *word[:2]), expected(n, *word[:1:-1])
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(m, h, strict=True))
    _, dom = inner(start, end, [s for s, _, _ in p], [s for s, _, _ in q])
    forced = all(dom[j] == [(p[j][1], q[j][1])] for j in range(2 * r))
    report(r=r, forced=forced, sends=[p[j][1] for j in range(r, 2 * r)])
    require(forced, "inner ambiguity")


if __name__ == "__main__":
    count = int(sys.argv[1])
    require(count in (3, 4, 5), "r")
    if count == 3:
        refine(1, ((),) * 5, ((),) * 4)
    audit(count)
