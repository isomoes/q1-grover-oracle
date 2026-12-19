"""An outer-layer relaxation for a shorter nine-wire certificate."""

from itertools import product
from propagate import change, compatible, expected, opposite
from saturated import shifted
from width import apply, dual, report, require, unit


def row(start, j, code):
    return change(start[j], code, start[abs(code) - 1]) if code else start[j]


def agrees(j, s, k, t):
    return s == t if j == k else compatible(j, s, k, t)


def allowed(start, j, status, domains):
    possible = [
        [row(start, k, t) for t in choices if agrees(j, status, k, t)]
        for k, choices in enumerate(domains)
    ]
    if not all(possible):
        return None
    return tuple({a[d] for z in possible for a in z} for d in (0, 1))


def pairs_at(start, end, j, front, back):
    left = {s: allowed(start, j, s, front) for s in front[j]}
    right = {t: allowed(end, j, t, back) for t in back[j]}
    for s, a in left.items():
        if a is None:
            continue
        f, h = row(start, j, s)
        for t, b in right.items():
            if b is None:
                continue
            g, k = row(end, j, t)
            x, y = f ^ g, h ^ k
            if not x or not y or (x in a[0] and y in b[1]) or (x in b[0] and y in a[1]):
                yield s, t


def matchings(dom, prefix=()):
    j = len(prefix)
    if j == len(dom):
        yield prefix
        return
    for s in sorted(dom[j]):
        if all(compatible(j, s, k, t) for k, t in enumerate(prefix)):
            yield from matchings(dom, prefix + (s,))


def choices(start, outer, j):
    n = len(start)
    a = row(start, j, outer[j])
    yield 0, a
    for k, s in enumerate(outer):
        if k != j:
            for code in (k + 1, -k - 1):
                yield code, change(a, code, row(start, k, s))
        if not s:
            for code in (k + 1 + n, -k - 1 - n):
                yield code, change(a, code, start[k])


def inner(start, end, l, r):
    n = len(start)
    dom = [
        {
            (x, y)
            for x, a in choices(start, l, j)
            for y, b in choices(end, r, j)
            if a == b
        }
        for j in range(n)
    ]
    sizes = []
    for _ in range(20):
        sizes.append(sum(map(len, dom)))
        new = [
            {
                p
                for p in row
                if all(
                    not 0 < abs(c) <= n
                    or any(q[d] == opposite(j, c) for q in dom[abs(c) - 1])
                    for d, c in enumerate(p)
                )
            }
            for j, row in enumerate(dom)
        ]
        if dom == new:
            break
        dom = new
    return sizes, list(map(sorted, dom))


def refine(n, data, word):
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(apply(n, data), dual(n, data), strict=True))
    p = expected(n, *word[:2])
    q = expected(n, *word[:1:-1])
    front = back = [{s for s in range(-n, n + 1) if abs(s) != j + 1} for j in range(n)]
    for step in range(20):
        pairs = [list(pairs_at(start, end, j, front, back)) for j in range(n)]
        for j, options in enumerate(pairs):
            require((p[j][0], q[j][0]) in options, "lost outer", j)
        a = [{s for s, _ in items} for items in pairs]
        b = [{t for _, t in items} for items in pairs]
        report(
            n=n,
            step=step + 1,
            sizes=list(map(len, pairs)),
            left=list(map(sorted, a)),
            right=list(map(sorted, b)),
        )
        if (a, b) == (front, back):
            break
        front, back = a, b
    left, right = list(matchings(front)), list(matchings(back))
    require(len(left) * len(right) <= 1000000, "too many pairs")
    found = []
    for l, r in product(left, right):
        if not all(
            (s, t) in options for s, t, options in zip(l, r, pairs, strict=True)
        ):
            continue
        if all(
            list(pairs_at(start, end, j, [{s} for s in l], [{t} for t in r]))
            for j in range(n)
        ):
            found.append((l, r))
    require(found == [(tuple(x[0] for x in p), tuple(x[0] for x in q))], "outer", found)
    l, r = found[0]
    sizes, dom = inner(start, end, l, r)
    require(all((p[j][1], q[j][1]) in dom[j] for j in range(n)), "lost inner")
    sends = [j for j in range(n) if all(c > n for c, _ in dom[j])]
    require(n != 1 or not sends, "identity")
    report(
        n=n,
        matchings=[len(left), len(right)],
        outer=found,
        internal_sizes=sizes,
        remaining=dom,
        send_targets=sends,
    )


if __name__ == "__main__":
    refine(1, ((),) * 5, ((),) * 4)
    refine(9, *shifted(3, 2, 0))
