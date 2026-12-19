"""Linear-time four-layer width reduction after normalize."""

from .normalize import Result, _Layer, normalize


def worst(n: int) -> int:
    """Sharp worst-case borrowed width at depth four."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")
    return max(0, n // 3 - int(n in (3, 6) or n % 3 == 1))


def _move(n, r, table):
    """Try one orientation. Keep all relay gates until a move is chosen."""
    left, u, v, right = table
    for w in range(n, n + r):
        forward = left.src[w] is not None
        x, y = (left.src[w], u.dst[w]) if forward else (u.src[w], left.dst[w])
        p = u.dst[x] if forward else u.src[y]
        direct = left.free(y if forward else x)
        if not (direct or left.free(p) or v.free(p)):
            continue

        for layer in table:
            layer.pop(w if layer.dst[w] is not None else layer.src[w])
        if direct:
            left.add(x, y)
        else:
            (left if left.free(p) else v).add(*u.pop(x if forward else p))
            u.add(x, y)
        return w
    return None


def _paired(left, right, x, y, p):
    """Two A relays, exchanged partners: borrowed-six.md §2, left table."""
    if all((y[i], p[i]) in left or (p[i], y[i]) in left for i in range(2)):
        first = tuple((x[i], y[i] if (y[i], p[i]) in left else p[i]) for i in range(2))
        return first, left, ((p[0], y[1]), (p[1], y[0])), right
    for i, j in ((0, 1), (1, 0)):
        if (p[j], y[i]) in left:
            (other,) = (g for g in left if g != (p[j], y[i]))
            return (
                (other, (x[i], y[i]), (x[j], p[j])),
                ((x[i], p[i]), (x[j], y[j])),
                ((p[i], y[j]), (x[j], y[i])),
                right,
            )


def _cycle(left, right, x, y, p):
    out = _paired(left, right, x, y, p)
    if out:
        return out
    rho = dict(zip(x + y + p, y + x + p[::-1]))

    def star(layer):
        return tuple((rho[b], rho[a]) for a, b in layer)

    out = _paired(star(right), star(left), x, y, p)
    if out:
        return tuple(map(star, out[::-1]))

    # Remaining rows of §3: same-group pairs on both, one or neither side.
    e = tuple(zip(x, y))
    u, v = tuple(zip(x, p)), tuple(zip(p, y[::-1]))
    Y = next((g for g in left if g[0] in y and g[1] in y), None)
    X = next((g for g in right if g[0] in x and g[1] in x), None)
    if Y:
        (P,) = (g for g in left if g != Y)
        i, j = map(y.index, Y)
    if X:
        (Q,) = (g for g in right if g != X)
    if X and Y:
        first = e[j] if X[0] == x[i] else (x[j], y[i])
        return (P, first), (Y,) + u, (X,) + v, (Q, e[i])
    if X:
        j, i = map(x.index, X)
        return (u[i], (x[j], y[i])), left, (X,) + v, (Q,) + e
    if Y:
        return (P,) + e, (Y,) + u, right, ((p[j], y[i]), (x[i], y[j]))
    cross = (x[0], y[1])
    return (
        (cross, (y[0], p[1])),
        (e[0], (y[1], p[0]), u[1]),
        ((p[0], x[0]), v[1], e[1]),
        (cross, (p[1], x[1])),
    )


def _six(table):
    left, u, v, right = table
    if left.src[6] is None and left.src[7] is None:
        return _six(table[::-1])[::-1]
    # Normalize numbers A before B.
    a, b = left.src[6], u.dst[6]
    mixed = left.src[7] is None
    c, d = (u.src[7], left.dst[7]) if mixed else (left.src[7], u.dst[7])
    p, q = u.dst[a], v.src[b]
    l, first, second, r = (
        tuple(g for g in layer.gates() if max(g) < 6) for layer in table
    )
    if p == q:
        return l, second, first, r
    if mixed:
        return l, ((a, p), (q, b), (c, d)), ((a, b), (q, d), (c, p)), r
    return _cycle(l, r, (a, c), (b, d), (p, q))


def tighten(n: int, b: int, layers: list | tuple) -> Result:
    """Same input contract, data schedule and pre-compression count as normalize."""
    old = normalize(n, b, layers)
    r = old.borrowed
    if r <= worst(n):
        return old

    # Re-index the expanded schedule verbatim; never cancel common gates again.
    table = tuple(_Layer(n + r) for _ in old.four)
    for index, layer in zip(table, old.four):
        for gate in layer:
            index.add(*gate)
    hole = _move(n, r, table) or _move(n, r, table[::-1])
    if hole is None:
        if n == 6:
            return Result(_six(table), old.data, 0, old.relays)
        hole = next(i for i in range(n) if all(layer.free(i) for layer in table))

    # The final relay fills the removed relay's slot or an idle data wire.
    last = n + r - 1

    def name(i):
        return hole if i == last else i

    four = tuple(tuple((name(i), name(j)) for i, j in layer.gates()) for layer in table)
    return Result(four, old.data, r - 1, old.relays)
