"""Bounded search for four-layer width witnesses on six and eight data wires."""

import sys
from itertools import product
from saturated import expand
from width import cycle, perfect
from width import Cut, actual, apply, dual, matchings, replay, report, require, unit


def candidates(n, r):
    x, y = tuple(range(r)), tuple(range(r, 2 * r))
    partners = tuple(range(2 * r, n))
    p, q = partners[:r], partners[1 : r + 1]
    u, v = tuple(zip(x, p)), tuple(zip(q, y))
    bridge = tuple(zip(x, y))
    put = tuple((i, n + i) for i in x)
    send = tuple((n + i, r + i) for i in x)

    def build(l, a, b, last):
        data = (l, u + a, bridge, v + b, last)
        word = (l + put, u + a + send, v + b + put, last + send)
        return data, word

    if n == 6:
        yield build(((1, 3), (2, 4)), ((3, 4),), ((4, 2),), ((3, 0), (2, 5)))
    else:
        yield build(
            ((2, 6), (3, 4), (5, 7)), ((6, 7),), ((7, 4),), ((6, 0), (4, 1), (7, 5))
        )

    def maximum(wires):
        return [m for m in matchings(wires) if len(m) == len(wires) // 2]

    left, right = maximum(y + partners), maximum(x + partners)
    out = [m for m in left if set(y) <= {i for i, _ in m}]
    back = [m for m in right if set(x) <= {j for _, j in m}]
    a = maximum(tuple(i for i in partners if i not in p))
    b = maximum(tuple(i for i in partners if i not in q))
    state = 20261218 + n

    def pick(pool):
        nonlocal state
        state = (1664525 * state + 1013904223) % (1 << 32)
        return pool[(state * len(pool)) >> 32]

    for k in range(1199):
        yield build(
            pick(left if k % 4 else out),
            pick(a) if n == 8 or k % 7 != 5 else (),
            pick(b) if n == 8 or k % 7 != 6 else (),
            pick(right if k % 4 else back),
        )


def controls(cut):
    n = cut.n
    blank = ((), (0,) * n)
    require(next(cut.meet(unit(n), unit(n))) == (blank, blank), "identity")
    gate = ((0, 1),)
    expected = ((), (-2, 1) + (0,) * (n - 2))
    require(actual((), gate, n) == expected and expand(expected, n) == ((), gate))
    require((expected, blank) in cut.meet(apply(n, (gate,)), dual(n, (gate,))))
    report(n=n, controls="passed", layers=len(cut.layers))


def test(cut, r, index, data, word):
    n = cut.n
    m, h = apply(n, data), dual(n, data)
    require(apply(n + r, word) == m + unit(n + r)[n:], "expansion")
    witness = actual(*word[:2], n), actual(*word[:1:-1], n)
    hist, count, seen, low = {}, 0, False, []
    base = dict(n=n, r=r, index=index, rows=m, dual=h, data=data, borrowed=word)
    for pair in cut.meet(m, h):
        count += 1
        seen |= pair == witness
        a, b = (sum(abs(code) > n for code in codes) for _, codes in pair)
        key = f"{a},{b}"
        hist[key] = hist.get(key, 0) + 1
        if max(a, b) >= r:
            continue
        low.append(pair)
        trial = expand(pair[0], n) + expand(pair[1], n)[::-1]
        t = max(a, b)
        if apply(n + t, trial) == m + unit(n + t)[n:]:
            replay(m, t, trial)
            report(
                **base,
                complete=False,
                checked=count,
                paths=hist,
                smaller=trial,
                smaller_width=t,
                low=low,
            )
            return False
    require(seen, "missing projection", m)
    replay(m, 0, data)
    replay(m, r, word)
    report(
        **base,
        complete=True,
        checked=count,
        paths=hist,
        low=low,
        witness=witness,
        criterion="replay" if low else "paths",
    )
    return True


def cycles(cut):
    for k, (l, last) in enumerate(
        product(perfect((2, 3, 4, 5)), perfect((0, 1, 4, 5))), 1
    ):
        data, double = cycle(2, l, last)
        m, h = apply(6, data), dual(6, data)
        require(apply(8, double) == m + (64, 128))
        hist, single = {}, None
        base = dict(
            n=6, family="cycle", index=k, rows=m, dual=h, data=data, double=double
        )
        for count, pair in enumerate(cut.meet(m, h), 1):
            a, b = (sum(abs(c) > 6 for c in codes) for _, codes in pair)
            key = f"{a},{b}"
            hist[key] = hist.get(key, 0) + 1
            if max(a, b) > 1:
                continue
            word = expand(pair[0], 6) + expand(pair[1], 6)[::-1]
            if not max(a, b):
                replay(m, 0, word)
                report(**base, complete=False, checked=count, paths=hist, smaller=word)
                break
            if apply(7, word) == m + (64,):
                single = word
        else:
            require(hist, "no pair")
            if single is not None:
                return test(cut, 1, k, data, single)
            report(**base, complete=True, paths=hist, no_single=True)


def six(cut, followup):
    def outer(wires, required):
        return [
            m
            for m in matchings(wires)
            if (followup or len(m) == 2) and required <= {i for e in m for i in e}
        ]

    k = 0 if followup else 144
    for e, f, l, last in product(
        ((3, 4), (4, 3)),
        ((2, 5), (5, 2), (2, 4), (4, 2)) if followup else ((2, 4), (4, 2)),
        outer(range(1, 6), {1, 2}),
        outer((0, 2, 3, 4, 5), {0, 3}),
    ):
        if 4 in f and (
            (followup and len(l + last) == 4) or not any(5 in edge for edge in l + last)
        ):
            continue
        k += 1
        u, v = ((0, 2), e), ((3, 1), f)
        data = (l, u, ((0, 1),), v, last)
        word = (l + ((0, 6),), u + ((6, 1),), v + ((0, 6),), last + ((6, 1),))
        if test(cut, 1, k, data, word):
            return True
    return False


def initial():
    for n, r in ((6, 1), (8, 2)):
        cut = Cut(n)
        controls(cut)
        for k, (data, word) in enumerate(candidates(n, r), 1):
            if test(cut, r, k, data, word):
                break
        else:
            report(n=n, exhausted=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["run1"]:
        initial()
        sys.exit(0)
    require(sys.argv[1:] in ([], ["run2"], ["run3"]))
    cut = Cut(6)
    controls(cut)
    if sys.argv[1:] == ["run2"]:
        report(n=6, found=cycles(cut) or six(cut, False))
    else:
        report(n=6, found=six(cut, True))
