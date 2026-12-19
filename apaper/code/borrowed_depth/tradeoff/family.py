"""Construct the two optimal schedules at four slots and the optimum at five.

For every n >= 8 the underlying map is fixed. Its k labeled copies occupy
consecutive n-wire data blocks, followed by a pool of borrowed positions.
See apaper/theory/borrowed-tradeoff.md and borrowed-projection.md.
"""


def _natural(*xs):
    if any(type(x) is not int or x < 0 for x in xs):
        raise ValueError("expected nonnegative integer parameters")


def first_budget(n: int) -> int | None:
    """First cap for a saving on an already four-layer-feasible target."""
    _natural(n)
    return (n + 21) // 2 if n >= 8 else None


def optimum(n: int, k: int, b: int, depth: int) -> int | None:
    """Minimum gate count for k copies of this witness; None if infeasible."""
    _natural(k, b, depth)
    c = first_budget(n)
    if c is None:
        raise ValueError("the witness family starts at eight data wires")
    if k == 0:
        return 0
    if depth < 4:
        return None
    if depth == 4:
        return k * (c + 1) - min(k, b)
    return k * (c - 3)


_PLAIN = (
    ((0, 1), (2, 5), (4, 3), (6, 7)),
    ((3, 1), (4, 5), (6, 0), (7, 2)),
    ((1, 5), (3, 2), (4, 0), (6, 7)),
    ((0, 2), (5, 3), (6, 4)),
)
_FIVE = (
    ((1, 5), (3, 2)),
    ((0, 2), (4, 3)),
    ((0, 1),),
    ((2, 5), (3, 1), (6, 4)),
    ((4, 0), (5, 3), (7, 2)),
)


def schedule(n: int, k: int, b: int, depth: int):
    """Return ordered layers of disjoint (control, target) pairs.

    Returns None if no schedule meets the deadline. No allocation depends
    on the number of unused borrowed wires or unused time slots.
    """
    g = optimum(n, k, b, depth)
    if g is None:
        return None
    if not k:
        return ()
    result = [[] for _ in range(min(depth, 5))]
    for copy in range(k):
        start = n * copy
        borrow = depth == 4 and copy < b
        layers = _FIVE if depth >= 5 or borrow else _PLAIN
        if borrow:
            layers = _FIVE[:2] + _FIVE[3:]
            workspace = k * n + copy
            for t in (0, 2):
                result[t].append((start, workspace))
                result[t + 1].append((workspace, start + 1))
        for dest, layer in zip(result, layers, strict=True):
            dest.extend((start + i, start + j) for i, j in layer)
        if n % 2:
            slot = -1 if depth == 4 and not borrow else 0
            result[slot].append((start + 7, start + 8))
        for i in range(8 + n % 2, n, 2):
            result[0].append((start + i, start + i + 1))
    return tuple(tuple(layer) for layer in result)
