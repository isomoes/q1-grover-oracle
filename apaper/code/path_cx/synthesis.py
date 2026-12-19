"""Directed path CX. A word is a tuple of edge indices in execution order."""


def flags(labels):
    """Return a,b from §2 of theory/path-cx.md; endpoints are not relays."""
    if any(c not in "ZPD" for c in labels):
        raise ValueError(labels)
    return (False, *(c != "Z" for c in labels)), (*(c != "P" for c in labels), False)


def costs(labels, weights=None):
    """Yield (weighted cost, center) in one scan; V = vertex, E = edge."""
    a, b = flags(labels)
    d = len(a)
    if weights is None:
        weights = (1,) * d
    if len(weights) != d or any(w < 0 for w in weights):
        raise ValueError(weights)
    left = 0
    right = sum((2 + 2 * b[i]) * w for i, w in enumerate(weights))
    for i, w in enumerate(weights):
        if i > 0:
            yield left + right, ("V", i)
        right -= (2 + 2 * b[i]) * w
        if not a[i] and not b[i]:
            yield left + w + right, ("E", i)
        left += (2 + 2 * a[i]) * w


def profile(labels, center):
    """Predicted multiplicities, computed independently of the word."""
    a, b = flags(labels)
    kind, k = center
    return tuple(
        2 + 2 * a[i] if i < k else 1 if kind == "E" and i == k else 2 + 2 * b[i]
        for i in range(len(a))
    )


def circuit(labels, center):
    """The two constructions in §3. All d+1 wires remain live throughout."""
    a, b = flags(labels)
    kind, k = center
    d = len(a)
    if kind == "V" and 0 < k < d:
        bridge = ()
    elif kind == "E" and 0 <= k < d and not a[k] and not b[k]:
        bridge = (k,)
    else:
        raise ValueError(center)
    left = range(k)
    right = range(k + len(bridge), d)
    u = tuple(i for i in reversed(left) if a[i]) + tuple(left)
    v = tuple(i for i in right if b[i]) + tuple(reversed(right))
    return u + v + bridge + u[::-1] + v[::-1]
