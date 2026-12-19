"""One width-reducing step on an expanded four-layer budget schedule."""

from .normalize import Schedule, _Layer
from .tighten import _move, _six


def _index(width, four, dual=False):
    table = tuple(_Layer(width) for _ in four)
    for layer, gates in zip(table, four):
        for i, j in gates:
            if dual:
                layer.add(j, i)
            else:
                layer.add(i, j)
    return table


def _gate(layer, i):
    """Gate incident to a busy wire, in control-target order."""
    if layer.dst[i] is not None:
        return i, layer.dst[i]
    return layer.src[i], i


def _mate(layer, i):
    return layer.dst[i] if layer.dst[i] is not None else layer.src[i]


def _drop(table, w):
    for layer in table:
        layer.pop(_gate(layer, w)[0])


def _pack(table, last, hole, dual=False):
    """Rename the last borrowed wire into a vacated slot or idle data wire."""

    def name(i):
        return hole if i == last else i

    return tuple(
        tuple(
            (name(j), name(i)) if dual else (name(i), name(j)) for i, j in layer.gates()
        )
        for layer in table
    )


def _direct(order, w):
    """Direct CNOT of either relay type, independent of time reversal."""
    left, u, _, _ = order
    if left.src[w] is not None:
        return left.src[w], u.dst[w]
    return u.src[w], left.dst[w]


def _front(order, wires):
    """Return the U-side endpoints and their partners, in relay order."""
    left, u, _, _ = order
    x = tuple(_mate(left, w) for w in wires)
    return x, tuple(_mate(u, i) for i in x)


def _clear_exit(u, v, right, t):
    """Free t in both middle layers, moving at most one gate to R.

    Called only outside a common partner set. The other end of any
    middle gate on t is then outside the six distinguished wires too.
    """
    if u.free(t):
        if v.free(t):
            return True
        layer = v
    else:
        if not v.free(t) or not v.free(_mate(u, t)):
            return False
        layer = u
    i, j = _gate(layer, t)
    if not right.free(i) or not right.free(j):
        return False
    right.add(*layer.pop(i))
    return True


def _fork(order, w, x, y, p, q, core):
    """A relay x -> y with U: x -> p and V: q -> y."""
    left, u, v, right = order
    if p == q:
        # The path through p already contributes x to y. Reverse the path
        # order to cancel that contribution together with the direct gate.
        _drop(order, w)
        first, last = u.pop(x), v.pop(q)
        u.add(*last)
        v.add(*first)
        return True

    if _mate(left, y) == p:
        _drop(order, w)
        u.pop(x)
        i, j = left.pop(_gate(left, y)[0])
        left.add(x, i)
        u.add(i, j)
        return True

    # x -> y and x -> p play symmetric roles. Move x -> z ahead of
    # the outer gate; only z -> t needs a compensating x -> t.
    for z, other in ((y, p), (p, y)):
        t = _mate(left, z)
        if not (u.free(t) and v.free(t)):
            if core is None or t in core or not _clear_exit(u, v, right, t):
                continue
        _drop(order, w)
        u.pop(x)
        i, j = left.pop(_gate(left, z)[0])
        left.add(x, z)
        u.add(x, other)
        u.add(i, j)
        if i == z:
            v.add(x, t)
        return True
    return False


def _correction(first, second):
    """Third edge when interchanging two CNOTs sharing exactly one wire."""
    i, j = first
    k, l = second
    if j == k:
        return i, l
    if l == i:
        return k, j
    return None


def _exchange(order, w, x, y, q):
    """q is a V partner but not a U partner; F is the U edge on q."""
    left, u, v, right = order
    a = _mate(u, q)
    f = _gate(u, q)
    h = (q, y)
    if left.free(q) and left.free(a):
        _drop(order, w)
        left.add(*u.pop(f[0]))
        u.add(*v.pop(q))
        v.add(x, y)
        return True

    if v.free(a) and right.free(a):
        _drop(order, w)
        u.pop(f[0])
        u.add(*v.pop(q))
        v.add(*f)
        v.add(x, y)
        if f[1] == q:
            right.add(a, y)
        return True

    if left.free(q) == left.free(a):
        return False
    z = a if left.free(q) else q
    b = _mate(left, z)
    if not (u.free(b) and v.free(b) and right.free(b)):
        return False

    # D F H = F J H K Z (chronological). Of D and the first correction,
    # J touches a and K touches q. Z repairs the interchange of K and H.
    d = _gate(left, z)
    c = _correction(d, f)
    j, k = (d, c) if z == a else (c, d)
    _drop(order, w)
    left.pop(d[0])
    left.add(*u.pop(f[0]))
    u.add(*v.pop(q))
    if j is not None:
        u.add(*j)
    v.add(x, y)
    if k is not None:
        v.add(*k)
        correction = _correction(k, h)
        if correction is not None:
            right.add(*correction)
    return True


def _closed(table, core, wires):
    """Restrict a closed component to labels 0..7 for tighten._six."""
    left = table[0]
    # _six expects A before B if the two relay types differ.
    labels = sorted(core) + sorted(wires, key=lambda w: left.src[w] is None)
    local = {i: j for j, i in enumerate(labels)}
    block = tuple(_Layer(8) for _ in table)
    outside = []
    for layer, small in zip(table, block):
        rest = []
        for i, j in layer.gates():
            if i in local and j in local:
                small.add(local[i], local[j])
            elif i in local or j in local:
                return None
            else:
                rest.append((i, j))
        outside.append(tuple(rest))
    return tuple(
        rest + tuple((labels[i], labels[j]) for i, j in gates)
        for rest, gates in zip(outside, _six(block))
    )


def reduce_one(n: int, four: Schedule) -> Schedule | None:
    """Try to remove at least one borrowed wire without increasing gate count.

    Input is budget(...).four or a previous successful reduction: four
    directed matchings with one or two disjoint-endpoint, fully expanded
    relays numbered consecutively from n. Outer slots may be vacant. The
    data gates must obey Width.Form, including both middle direction
    restrictions (BorrowedWidthBase.lean). This internal routine does
    not validate the input; call cap.compress for untrusted schedules.

    Return an immutable schedule or None if no move applies. For k = 1, 2
    the respective sufficient conditions are 2*g - n < 18, 29, where g
    counts all input gates. Time and auxiliary space are linear in n.
    """
    last = max((max(g) for g in four[0]), default=-1)
    if last < n:
        return None
    wires = range(n, last + 1)
    table = _index(last + 1, four)
    orders = table, table[::-1]

    # _move assumes every relay has both partners. A previous deletion
    # can leave an endpoint free, so check both orientations first.
    for order in orders:
        left, u, v, _ = order
        x, partners = _front(order, wires)
        for w, p in zip(wires, partners):
            if p is None:
                direct = _direct(order, w)
                _drop(order, w)
                u.add(*direct)
                return _pack(table, last, w)
        if len(wires) == 2 and partners[0] == x[1]:
            # Opposite relay types joined by a middle bridge.
            direct = tuple(_direct(order, w) for w in wires)
            for w in wires:
                _drop(order, w)
            v.add(*u.pop(_gate(u, x[0])[0]))
            for gate in direct:
                u.add(*gate)
            return tuple(layer.gates() for layer in table)

    for order in orders:
        hole = _move(n, len(wires), order)
        if hole is not None:
            return _pack(table, last, hole)
    for i in range(n):
        if all(layer.free(i) for layer in table):
            return _pack(table, last, i)

    # Keep the other relay expanded throughout: its four occupied slots
    # are unavailable to all edits. Reversal handles the opposite side,
    # and transposing each gate turns a B relay into an A relay.
    x, p = _front(table, wires)
    y, q = _front(table[::-1], wires)
    core = set(x + y + p) if len(wires) == 2 and set(p) == set(q) else None
    for dual in (False, True):
        work = _index(last + 1, four, dual=True) if dual else table
        for order in (work, work[::-1]):
            left, u, v, _ = order
            _, partners = _front(order, wires)
            for w in wires:
                if left.src[w] is None:
                    continue
                i, j = _direct(order, w)
                first, second = u.dst[i], v.src[j]
                if _fork(order, w, i, j, first, second, core):
                    return _pack(work, last, w, dual)
                if second not in partners and _exchange(order, w, i, j, second):
                    return _pack(work, last, w, dual)
    if core is not None:
        return _closed(table, core, wires)
    return None
