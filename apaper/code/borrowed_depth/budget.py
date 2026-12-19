"""Four-layer CNOT compression with a joint gate and width bound."""

from .normalize import Result, _Layer
from .tighten import _move, tighten


def _outer(w, table):
    """Can the extra gate or its U partner move into L?"""
    left, u, _, _ = table
    if left.src[w] is not None:  # A: x -> w, w -> y; U contains x -> p
        return left.free(u.dst[w]) or left.free(u.dst[left.src[w]])
    # B: w -> y, x -> w; U contains p -> y
    return left.free(u.src[w]) or left.free(u.src[left.dst[w]])


def budget(n: int, b: int, layers: list | tuple) -> Result:
    """As tighten, also cap borrowed at max(0, (2*input_gates - n)//13)."""
    old = tighten(n, b, layers)
    if not old.borrowed:
        return old
    width = n + old.borrowed
    table = tuple(_Layer(width) for _ in old.four)
    for index, layer in zip(table, old.four):
        for gate in layer:
            index.add(*gate)

    # _move(w, 1, ...) considers only wire w, preferring outer moves.
    # Outer moves can free a partner in U or V, but never free another
    # relay's outer slot. Defer all middle crossings until both sides settle.
    orders = table, table[::-1]
    pending = []
    for w in range(n, width):
        for order in orders:
            if _outer(w, order):
                _move(w, 1, order)
                break
        else:
            pending.append(w)

    # A crossing vacates a partner that was free on the opposite side:
    # no other surviving relay can have that partner on either side.
    kept = [w for w in pending if not any(_move(w, 1, t) for t in orders)]

    # Remaining endpoints already occur in data gates. Use each idle data
    # wire once, then pack the borrowed suffix without changing data labels.
    idle = (i for i in range(n) if all(layer.free(i) for layer in table))
    name = list(range(width))
    count = 0
    for w in kept:
        name[w] = next(idle, n + count)
        if name[w] >= n:
            count += 1
    four = tuple(tuple((name[i], name[j]) for i, j in t.gates()) for t in table)
    return Result(four, old.data, count, old.relays)
