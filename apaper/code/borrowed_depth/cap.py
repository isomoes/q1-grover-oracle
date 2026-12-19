"""Four CNOT matching layers with a fixed gate cap and strict restoration.

The bounds describe the entire class of actions on n data wires. Compressing
a supplied schedule does not determine its individual optimum.
"""

from .budget import budget
from .local_moves import reduce_one
from .normalize import Result, Schedule
from .tighten import worst


def cap_width(n: int, g: int) -> int:
    """Least borrowed budget that suffices for *all* feasible actions."""
    w = worst(n)
    if type(g) is not int or g < 0:
        raise ValueError("gate cap must be a nonnegative integer")
    excess = 2 * g - n
    if excess < 18:
        return 0
    if excess < 29:
        return min(w, 1)
    return min(w, excess // 13)


def first_cost(n: int, k: int) -> int | None:
    """First gate cap at which the kth wire adds an action; None if never."""
    w = worst(n)
    if type(k) is not int or k <= 0:
        raise ValueError("expected a positive width step")
    if k > w:
        return None
    overhead = 18 if k == 1 else 29 if k == 2 else 13 * k
    return (n + overhead + 1) // 2


def _plain(value):
    # A custom metaclass can override equality even on the class itself.
    return type(value) is list or type(value) is tuple


def compress(n: int, b: int, layers: list | tuple) -> Result:
    """Rewrite a valid schedule using at most cap_width(n, input_gate_count).

    Use plain lists or tuples for the schedule, each layer and each gate.
    As in normalize, invalid inputs raise ValueError. Only the four-layer
    output is further compressed. The data-only output retains the original
    direct elimination and its three-gate saving per extracted relay.
    """
    # Validation iterates the gates, whereas the cap counts them by length.
    # A user-defined container can disagree on these two operations.
    if (
        not _plain(layers)
        or len(layers) > 4
        or any(
            not _plain(layer) or any(not _plain(gate) for gate in layer)
            for layer in layers
        )
    ):
        raise ValueError("expected at most four layers using plain lists or tuples")
    old = budget(n, b, layers)
    limit = cap_width(n, sum(map(len, layers)))
    if old.borrowed <= limit:
        return old
    # For k >= 3 budget already attains the class bound. Below the first
    # two thresholds it can overshoot by at most one borrowed wire.
    four = reduce_one(n, old.four)
    if four is None:
        raise RuntimeError("missing width-reducing move below the gate threshold")
    borrowed = max((max(g) + 1 - n for g in four[0] if max(g) >= n), default=0)
    if borrowed > limit:
        raise RuntimeError("width-reducing move failed to reach the class bound")
    return Result(four, old.data, borrowed, old.relays)


# Data-only L, U, V, R pieces of the small certified witnesses. In each
# case the extra direct gates i -> i+k expand on k fresh wires.
_BASE = {
    (5, 1): (
        ((1, 2), (3, 4)),
        ((0, 3), (2, 4)),
        ((2, 1), (4, 3)),
        ((3, 0), (2, 4)),
    ),
    (6, 1): (
        ((1, 5), (2, 4)),
        ((0, 2), (4, 3)),
        ((3, 1), (2, 5)),
        ((4, 0), (5, 3)),
    ),
    (8, 2): (
        ((2, 6), (3, 7), (4, 5)),
        ((0, 4), (1, 5)),
        ((4, 3), (5, 2), (6, 7)),
        ((5, 4), (6, 0), (7, 1)),
    ),
    (9, 2): (
        ((4, 5), (2, 6), (3, 7)),
        ((0, 4), (1, 5), (6, 7)),
        ((5, 2), (4, 3), (7, 8)),
        ((1, 0), (5, 4)),
    ),
}


def _cycle(k: int) -> Schedule:
    """The three certified seeds have k = 3, 4, 5; k = 4 needs a shift."""
    shift = int(k == 4)
    return (
        tuple((k + (i - 1) % k, 2 * k + i) for i in range(k)),
        tuple((i, 2 * k + i) for i in range(k)),
        tuple((2 * k + i, k + (i + 1) % k) for i in range(k)),
        tuple((2 * k + i, (i - shift) % k) for i in range(k)),
    )


def _blocks(n, k):
    if k < 3:
        # Use a base of the same parity to avoid any one-wire remainder.
        size = (5 if n % 2 else 6) if k == 1 else (9 if n % 2 else 8)
        yield size, k, _BASE[size, k]
        return
    while k > 5:
        yield 9, 3, _cycle(3)
        k -= 3
    yield 3 * k, k, _cycle(k)


def witness(n: int, k: int) -> Schedule:
    """A four-layer example attaining first_cost(n,k), requiring k wires.

    Inputs and outputs 0..n-1 are data. The k borrowed wires follow.
    Every positive step through worst(n) has a witness. Use compress on
    this schedule to obtain a data-only five-layer implementation as well.
    """
    if first_cost(n, k) is None:
        raise ValueError("width step exceeds four-layer saturation")
    layers = [[], [], [], []]
    offset, wire = 0, n
    for size, count, base in _blocks(n, k):
        for out, layer in zip(layers, base):
            out.extend((offset + i, offset + j) for i, j in layer)
        for i in range(count):
            send = (offset + i, wire + i)
            receive = (wire + i, offset + count + i)
            for out, gate in zip(layers, (send, receive, send, receive)):
                out.append(gate)
        offset += size
        wire += count
    # No unused data wire: one would be able to serve as a relay.
    if (n - offset) % 2:
        layers[0].append((offset, offset + 1))
        layers[1].append((offset + 1, offset + 2))
        offset += 3
    layers[0].extend((i, i + 1) for i in range(offset, n, 2))
    return tuple(map(tuple, layers))
