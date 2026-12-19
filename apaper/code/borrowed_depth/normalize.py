"""Rewrite a supplied all-to-all CNOT schedule (borrowed-normal-form.md §§2–6)."""

from typing import NamedTuple

Gate = tuple[int, int]
Schedule = tuple[tuple[Gate, ...], ...]


class Result(NamedTuple):
    four: Schedule
    data: Schedule
    borrowed: int
    relays: int


class _Layer:
    """A directed matching. src[target] and dst[control] are inverse indices."""

    def __init__(self, width):
        self.src = [None] * width
        self.dst = [None] * width

    def free(self, i):
        return self.src[i] is None and self.dst[i] is None

    def add(self, i, j):
        if i == j or not self.free(i) or not self.free(j):
            raise ValueError("layer is not a matching")
        self.dst[i], self.src[j] = j, i

    def pop(self, i):
        j = self.dst[i]
        self.dst[i] = self.src[j] = None
        return i, j

    def gates(self):
        return tuple((i, j) for i, j in enumerate(self.dst) if j is not None)


def _read(n, b, layers):
    if any(type(k) is not int or k < 0 for k in (n, b)):
        raise ValueError("wire counts must be nonnegative integers")
    if not isinstance(layers, (list, tuple)) or len(layers) > 4:
        raise ValueError("expected a sequence of at most four layers")
    width = n + b
    rows = [{i} for i in range(width)]
    table = []
    for layer in layers:
        if not isinstance(layer, (tuple, list)):
            raise ValueError("expected a sequence of gates")
        index = _Layer(width)
        for gate in layer:
            if not isinstance(gate, (tuple, list)) or len(gate) != 2:
                raise ValueError("expected a control-target pair")
            if any(type(i) is not int or not 0 <= i < width for i in gate):
                raise ValueError("invalid wire index")
            i, j = gate
            index.add(i, j)
            rows[j] ^= rows[i]  # At most 2**depth terms per row.
        table.append(index)
    if any(rows[i] != {i} for i in range(n, width)):
        raise ValueError("borrowed wires must be restored")
    if any(k >= n for row in rows[:n] for k in row):
        raise ValueError("data depend on borrowed inputs")
    return table


def _extract(n, b, table):
    left, u, v, right = table
    for i, j in u.gates():
        if v.dst[i] == j:
            u.pop(i)
            v.pop(i)
    # After cancellation the pulse lemma forces the other two gates.
    forward, reverse = _Layer(n), _Layer(n)
    for group, outer, inner in ((forward, left, u), (reverse, right, v)):
        for wire in range(n, n + b):
            i, j = outer.src[wire], inner.dst[wire]
            if i is not None and j is not None and i < n and j < n:
                group.add(i, j)
    return forward, reverse


def _compress(a, b, u, v):
    # Forward (A) and reverse (B) relays: shared sources, then targets.
    for i, _ in a.gates():
        if b.dst[i] is not None:
            first, second = a.pop(i), b.pop(i)
            if first != second:
                u.add(*first)
                v.add(*second)
    for i, j in a.gates():
        if b.src[j] is not None:
            v.add(*a.pop(i))
            u.add(*b.pop(b.src[j]))

    # Remaining relay endpoints are disjoint. Each move changes only
    # endpoints of removed relays, so no earlier candidate needs revisiting.
    for group in (a, b):
        for i, j in group.gates():
            for layer in (u, v):
                if layer.free(i) and layer.free(j):
                    layer.add(*group.pop(i))
                    break
    for first, second, here, there in ((a, b, u, v), (b, a, v, u)):
        for i, _ in first.gates():
            q = here.dst[i]
            p = second.src[q]
            if p is not None:
                there.add(*here.pop(i))
                here.add(*first.pop(i))
                here.add(*second.pop(p))


def _small(table, x, y):
    """One forward relay, at most four data wires; §6 in time order."""
    left, u, v, right = table
    l, r = left.gates(), right.gates()
    p, q = u.dst[x], v.src[y]
    e, first, last = (x, y), (x, p), (q, y)
    if p == q:
        return l, (last,), (first,), r
    if left.free(y):
        return l + (e,), (first,), (last,), r
    if right.free(x):
        return l, (first,), (last,), r + (e,)
    if left.free(p):
        return l + (first,), (e,), (last,), r
    if right.free(q):
        return l, (first,), (e,), r + (last,)
    if left.dst[p] == y:
        return (e,), l, (first, last), r
    if right.dst[x] == q:
        return l, (first, last), r, (e,)
    return (first,), l + r, (e,), ()


def normalize(n: int, b: int, layers: list | tuple) -> Result:
    """Use data wires [0,n), borrowed wires [n,n+b); gates are (control,target).

    Accept nested lists/tuples in time order. Raise ValueError for malformed
    inputs or failure of the borrowed-wire contract. The four-layer result
    uses consecutive borrowed wires from n; data uses none. relays counts
    alternating paths before compression. No minimum-cost search is made.
    """
    table = _read(n, b, layers)
    if len(table) == 4:
        a, reverse_index = _extract(n, b, table)
    for layer in table:
        for i, j in layer.gates():
            if i >= n or j >= n:
                layer.pop(i)
    if len(table) < 4:
        data = tuple(layer.gates() for layer in table)
        return Result(data, data, 0, 0)

    count = len(a.gates()) + len(reverse_index.gates())
    _compress(a, reverse_index, table[1], table[2])
    forward, reverse = a.gates(), reverse_index.gates()
    middle = forward + reverse
    base = tuple(layer.gates() for layer in table)
    if not middle:
        return Result(base, base, 0, count)
    if n <= 4:
        if forward:
            data = _small(table, *forward[0])
        else:
            data = _small(table[::-1], *reverse[0])[::-1]
        return Result(data, data, 0, count)

    # Emit one direct layer, or expand each surviving relay on a fresh wire.
    data = base[:2] + (middle,) + base[2:]
    for wire, (i, j) in enumerate(middle, n):
        order = table if wire < n + len(forward) else table[::-1]
        for outer, inner in (order[:2], order[2:]):
            outer.add(i, wire)
            inner.add(wire, j)
    return Result(tuple(layer.gates() for layer in table), data, len(middle), count)
