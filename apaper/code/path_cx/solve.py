"""Exact synthesis with simultaneous edge caps and integer prices.

From the repository root: ``from apaper.code.path_cx.solve import solve``.
See §§2, 4 and 6 of ../../theory/path-cx.md. No matrix search is used here.
"""

from typing import NamedTuple

from . import synthesis


class Solution(NamedTuple):
    cost: int
    center: tuple[str, int]
    word: tuple[int, ...]


class Conflict(NamedTuple):
    """At least one listed edge must be allowed its corresponding minimum."""

    edges: tuple[int, ...]
    required: tuple[int, ...]


def minimal_centers(labels: str):
    """One representative per Pareto profile, ordered along the path."""
    if not isinstance(labels, str) or any(c not in "ZPD" for c in labels):
        raise ValueError(labels)
    # The control is the first Z marker, the target the last P marker.
    u = 0
    for v, kind in enumerate(labels + "P", 1):
        if kind == "D":
            continue
        if u is not None and kind == "P":
            yield ("E", u) if v == u + 1 else ("V", u + 1)
        u = v if kind == "Z" else None


def _vector(values, d, default):
    if values is None:
        return (default,) * d
    values = tuple(values)
    if len(values) != d or any(type(x) is not int or x < 0 for x in values):
        raise ValueError(values)
    return values


def solve(labels: str, *, budget=None, prices=None) -> Solution | Conflict:
    """Minimize cost, then gate count, then center key, in O(d) operations.

    Use a string of zero (Z), plus (P), and borrowed (D) relays. Both optional
    vectors contain d = len(labels) + 1 nonnegative integers in edge order.
    By default all centers are affordable and all prices are one.
    """
    if not isinstance(labels, str):
        raise ValueError(labels)
    a, b = synthesis.flags(labels)
    d = len(a)
    caps = _vector(budget, d, 4)  # Every center uses each edge at most four times.
    weights = _vector(prices, d, 1)
    first_left, last_right = d, -1
    for i, cap in enumerate(caps):
        left, right = 2 + 2 * a[i], 2 + 2 * b[i]
        floor = 1 if left == right == 2 else min(left, right)
        if cap < floor:
            return Conflict((i,), (floor,))
        if cap < right:
            if first_left < i:
                return Conflict((first_left, i), (2 + 2 * a[first_left], right))
            last_right = i
        if cap < left and first_left == d:
            first_left = i

    # Vertex k pays R starting at k; edge k pays R only *after* k.
    # At an edge center the one gate has passed the floor test above.
    cost, _, center = min(
        (cost, length, (kind, k))
        for (cost, (kind, k)), (length, _) in zip(
            synthesis.costs(labels, weights), synthesis.costs(labels), strict=True
        )
        if k <= first_left and last_right < k + (kind == "E")
    )
    return Solution(cost, center, synthesis.circuit(labels, center))
