"""Small exact bilinear formulas for compiler tests. Coordinates are row major.

For a p by p matrix X and p by b matrix Y, a term (a,h,w,sign) adds
sign * sum(X[a]) * sum(Y[h]) to each output listed in w. Repetitions
of a coordinate in a list are intentional, including in characteristic two.
The arrays in the asymptotic construction are never instantiated here.
"""


def seven():
    # Standard Strassen formula after reduction modulo two.
    return (
        ((0, 3), (0, 3), (0, 3), 1),
        ((2, 3), (0,), (2, 3), 1),
        ((0,), (1, 3), (1, 3), 1),
        ((3,), (0, 2), (0, 2), 1),
        ((0, 1), (3,), (0, 1), 1),
        ((0, 2), (0, 1), (3,), 1),
        ((1, 3), (2, 3), (0,), 1),
    )


def layouts(q, d):
    if not (1 <= q <= 3 and 0 <= d <= 4):
        raise ValueError("small grid test only")
    codes = []
    for x in range(1 << d):
        if all(4 * (x ^ y).bit_count() >= d for y in codes):
            codes.append(x)
            if len(codes) == q * q:
                break
    if len(codes) != q * q:
        raise ValueError("too few layouts")
    return tuple(
        sum(1 << (2 * j + ((x >> (d - j - 1)) & 1)) for j in range(d)) for x in codes
    )


def recoveries(q, b):
    """Each array is associated to distinct layouts, at most once per layout."""
    if not (1 <= q <= 3 and 1 <= b <= 4):
        raise ValueError("small grid test only")
    originals = [[] for _ in range(q * q)]
    for t in range(b):
        lines = {}
        for h in range(q * q):
            x, y = divmod(h, q)
            lines.setdefault(y - t * x, []).append(h)
        for subset in lines.values():
            yield tuple(subset), tuple((h, t) for h in subset), 1
            for k in subset:
                originals[k].extend((h, t) for h in subset if h != k)
    for k, calls in enumerate(originals):
        if len({h for h, _ in calls}) != len(calls):
            raise ValueError("intersecting recoveries")
        yield (k,), tuple(calls), -1


def extract(i, mask):
    x = j = 0
    while mask:
        bit = mask & -mask
        if i & bit:
            x |= 1 << j
        j += 1
        mask -= bit
    return x


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def grid(q, d, b):
    """Enumerate integer terms, first shared products then cross corrections."""
    layout = layouts(q, d)
    s = 1 << d
    p = q * s
    full = s * s - 1
    row = [
        [(h // q) * s + extract(i, full ^ c) for i in range(s * s)]
        for h, c in enumerate(layout)
    ]
    col = [
        [(h % q) * s + extract(i, c) for i in range(s * s)]
        for h, c in enumerate(layout)
    ]
    for subset, calls, sign in recoveries(q, b):
        if not calls:
            continue
        values = [
            tuple(row[h][i] * p + col[h][i] for h in subset) for i in range(s * s)
        ]
        for i, a in enumerate(values):
            y = tuple(col[h][i] * b + t for h, t in calls)
            w = tuple(row[h][i] * b + t for h, t in calls)
            yield a, y, w, sign
        for j, target in calls:
            for h, source in calls:
                if j == h:
                    continue
                vary = layout[j] & ~layout[h]
                for v in subsets(full ^ vary):
                    a = tuple(x for i in subsets(vary) for x in values[v | i])
                    y = (col[h][v] * b + source,)
                    w = (row[j][v] * b + target,)
                    yield a, y, w, -sign
