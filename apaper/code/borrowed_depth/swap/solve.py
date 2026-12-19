"""Exact permutation synthesis and deletion in at most five CNOT slots.

p[i] is the input required at output i. Permissions may conflict; gates
actually executed in one slot must be a matching. See borrowed-swap.md §4.
"""

from itertools import combinations
from typing import NamedTuple


class Plan(NamedTuple):
    layers: tuple[tuple[tuple[int, int], ...], ...]
    cost: int
    minimal_count: int


def _plain(x):
    return type(x) is tuple or type(x) is list


def _read(p, slots, prices, check_word):
    if not _plain(p):
        raise ValueError("expected a permutation on fixed labels")
    p = tuple(p)
    n = len(p)
    if any(type(i) is not int or not 0 <= i < n for i in p) or len(set(p)) != n:
        raise ValueError("expected a permutation of 0 through n-1")
    if not _plain(slots) or len(slots) > 5:
        raise ValueError("expected at most five slots")
    if prices is not None and (not _plain(prices) or len(prices) != len(slots)):
        raise ValueError("supply one price list per slot")

    # With five layers each support contains at most 32 input labels.
    rows = [{i} for i in range(n)] if check_word else None
    result = []
    for t, layer in enumerate(slots):
        if not _plain(layer):
            raise ValueError("expected a list or tuple of gates")
        if prices is not None and (
            not _plain(prices[t]) or len(prices[t]) != len(layer)
        ):
            raise ValueError("supply one price per gate")
        weights = {}
        used = set()
        for k, gate in enumerate(layer):
            if not _plain(gate) or len(gate) != 2:
                raise ValueError("expected (control, target)")
            i, j = gate
            if (
                type(i) is not int
                or type(j) is not int
                or not 0 <= i < n
                or not 0 <= j < n
                or i == j
            ):
                raise ValueError("expected distinct in-range wire labels")
            if (i, j) in weights:
                raise ValueError("duplicate directed gate in a slot")
            value = 1 if prices is None else prices[t][k]
            if type(value) is not int or value < 0:
                raise ValueError("prices must be nonnegative integers")
            weights[i, j] = value
            if rows is not None:
                if i in used or j in used:
                    raise ValueError("actual gates must form a matching")
                used.update((i, j))
                rows[j] ^= rows[i]
        result.append(weights)
    if rows is not None and any(rows[i] != {j} for i, j in enumerate(p)):
        raise ValueError("schedule does not realize the supplied permutation")
    return p, result


def _plan(p, weights):
    if any(p[j] != i for i, j in enumerate(p)):
        return None
    layers = [[] for _ in weights]
    total, count = 0, 1
    for i, j in enumerate(p):
        if i >= j:
            continue
        options = []
        for a, b, c in combinations(range(len(layers)), 3):
            for f, r in (((i, j), (j, i)), ((j, i), (i, j))):
                if f in weights[a] and r in weights[b] and f in weights[c]:
                    cost = weights[a][f] + weights[b][r] + weights[c][f]
                    options.append((cost, a, b, c, f, r))
        if not options:
            return None
        cost, a, b, c, f, r = min(options)
        layers[a].append(f)
        layers[b].append(r)
        layers[c].append(f)
        total += cost
        count *= len(options)
    return Plan(tuple(map(tuple, layers)), total, count)


def synthesize(p, allowed, *, prices=None) -> Plan | None:
    """Return a cheapest plan or None if the time-dependent graph is infeasible.

    Use plain lists or tuples throughout. Each slot lists distinct directed
    pairs; optional nonnegative integer prices follow the same slot and gate
    order. Default unit prices minimize CNOT count. minimal_count counts all
    inclusion-minimal schedules, irrespective of price. Empty slots stay put.
    Malformed inputs raise ValueError.
    """
    return _plan(*_read(p, allowed, prices, False))


def extract(p, word, *, prices=None) -> Plan:
    """Validate a realization and minimize its cost by deleting gates only.

    The price and output conventions are those of synthesize. Raise ValueError
    for invalid layers or an incorrect action, including a changed fixed point.
    """
    answer = _plan(*_read(p, word, prices, True))
    if answer is None:
        raise RuntimeError("valid five-slot permutation has no direct extraction")
    return answer
