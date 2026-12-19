"""Unrestricted word search on the directed path, independent of synthesis.py."""

from collections import deque


def offset(row):
    # Unit lower triangular: store only columns 0,...,row-1, in that order.
    return row * (row - 1) // 2


def step(matrix, edge):
    """Add row edge, including its implicit 1, to the next row over GF(2)."""
    diagonal = 1 << edge
    row = (matrix >> offset(edge)) & (diagonal - 1)
    return matrix ^ ((row | diagonal) << offset(edge + 1))


def accepting(labels):
    """All completions of the required submatrix; no gate bound is used."""
    d = len(labels) + 1
    target = 1 << offset(d)
    free = 0
    for r in range(1, d + 1):
        for c in range(r):
            if (c > 0 and labels[c - 1] == "Z") or (r < d and labels[r - 1] == "P"):
                free |= 1 << (offset(r) + c)
    subset = free
    while True:
        yield target | subset
        if subset == 0:
            return
        subset = (subset - 1) & free


def distances(d):
    """BFS to exhaustion. The pilot caps d at six (2^21 matrices)."""
    if not 1 <= d <= 6:
        raise ValueError(d)
    dist = bytearray([255]) * (1 << offset(d + 1))
    dist[0] = 0
    queue = deque([0])
    while queue:
        current = queue.popleft()
        for edge in range(d):
            nxt = step(current, edge)
            if dist[nxt] == 255:
                dist[nxt] = dist[current] + 1
                queue.append(nxt)
    if 255 in dist:
        raise RuntimeError("unvisited unit lower triangular matrix")
    return dist


def shortest(labels, dist):
    current = min(accepting(labels), key=dist.__getitem__)
    backward = []
    while current:
        for edge in range(len(labels) + 1):
            prev = step(current, edge)
            if dist[prev] + 1 == dist[current]:
                backward.append(edge)
                current = prev
                break
        else:
            raise RuntimeError("no BFS predecessor")
    return tuple(reversed(backward))


def dominates(x, y):
    return all(a <= b for a, b in zip(x, y, strict=True))


def frontiers(d):
    """Propagate all nondominated count vectors, without the proposed bounds."""
    if not 1 <= d <= 5:
        raise ValueError(d)
    labels = [[] for _ in range(1 << offset(d + 1))]
    start = (0,) * d
    labels[0].append(start)
    queue = deque([(0, start)])
    while queue:
        current, counts = queue.popleft()
        if counts not in labels[current]:
            continue
        for edge in range(d):
            nxt = step(current, edge)
            extra = counts[:edge] + (counts[edge] + 1,) + counts[edge + 1 :]
            seen = labels[nxt]
            if any(dominates(old, extra) for old in seen):
                continue
            seen[:] = [old for old in seen if not dominates(extra, old)]
            seen.append(extra)
            queue.append((nxt, extra))
    if not all(labels):
        raise RuntimeError("missing Pareto labels")
    return labels


def minimal(vectors):
    ordered = sorted(set(vectors))
    # A distinct dominator is lexicographically earlier.
    kept = []
    for v in ordered:
        if not any(dominates(x, v) for x in kept):
            kept.append(v)
    return kept
