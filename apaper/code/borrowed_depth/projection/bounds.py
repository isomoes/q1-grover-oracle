"""Evaluate a column-projection certificate for a labeled binary matrix.

Rows use bit i for input i. The caller supplies a column subset as a bit
mask. No matrix inversion or search for the best mask is performed here.
"""


def certificate(rows, columns: int):
    """Return (changed positions, novel projected values) as immutable sets.

    The sum of their cardinalities lower-bounds the number of CNOTs at any
    depth, even after adjoining any number of identity coordinates.
    """
    m = tuple(rows)
    size = 1 << len(m)
    if type(columns) is not int or not 0 <= columns < size:
        raise ValueError("invalid column mask")
    changed, seen, excluded = set(), set(), {0}
    for i, row in enumerate(m):
        if type(row) is not int or not 0 < row < size:
            raise ValueError("invalid row")
        unit = 1 << i
        if row != unit:
            changed.add(i)
        if unit & columns:
            excluded.update((unit, row & columns))
        else:
            seen.add(row & columns)
    return frozenset(changed), frozenset(seen - excluded)


def lower_bound(rows, columns: int) -> int:
    changed, tags = certificate(rows, columns)
    return len(changed) + len(tags)
