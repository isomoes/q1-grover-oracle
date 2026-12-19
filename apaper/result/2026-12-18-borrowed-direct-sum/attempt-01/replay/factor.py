"""Factor fixed-label CNOT schedules of depth at most four."""

from dataclasses import dataclass

Gate = tuple[int, int]
Schedule = tuple[tuple[Gate, ...], ...]


@dataclass(frozen=True)
class Factorization:
    layers: Schedule
    cores: tuple[tuple[int, ...], ...]
    borrowed: tuple[tuple[int, ...], ...]  # parallel to cores
    idle: tuple[int, ...]
    removed_common: int
    removed_idle: int
    crossing: int
    # (outer layer, source, relay, target, destination layer), zero-based
    returns: tuple[tuple[int, int, int, int, int], ...]


def _normalize(n, layers):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer width")
    if not isinstance(layers, (tuple, list)) or len(layers) > 4:
        raise ValueError("expected at most four layers")
    result = []
    for layer in layers:
        if not isinstance(layer, (tuple, list)):
            raise ValueError("expected a list or tuple of gates")
        used = set()
        gates = []
        for gate in layer:
            if not isinstance(gate, (tuple, list)) or len(gate) != 2:
                raise ValueError("expected a pair")
            for x in gate:
                if type(x) is not int or not 0 <= x < n or x in used:
                    raise ValueError("bad or repeated wire in layer")
                used.add(x)
            gates.append(tuple(gate))
        result.append(sorted(gates))
    return result + [[] for _ in range(4 - len(result))]


def _components(n, table):
    rows = [1 << i for i in range(n)]
    for layer in table:
        for i, j in layer:
            rows[j] ^= rows[i]
    adj = [[] for _ in rows]
    for i, bits in enumerate(rows):
        while bits:
            low = bits & -bits
            j = low.bit_length() - 1
            if i != j:
                adj[i].append(j)
                adj[j].append(i)
            bits -= low
    owner = [None] * n
    cores = []
    for start in range(n):
        if not adj[start] or owner[start] is not None:
            continue
        group = [start]
        owner[start] = len(cores)
        for i in group:
            for j in adj[i]:
                if owner[j] is None:
                    owner[j] = len(cores)
                    group.append(j)
        cores.append(tuple(sorted(group)))
    return tuple(cores), owner


def factor(n: int, layers: Schedule) -> Factorization:
    """Return four layers on the original labels. Accept nested lists or tuples.

    Each gate is (control, target). Raise ValueError for invalid schedules.
    No input is mutated. The chosen identity assignments need not be minimal.
    """
    table = _normalize(n, layers)
    common = set(table[1]).intersection(table[2])
    for k in (1, 2):
        table[k] = [g for g in table[k] if g not in common]
    cores, owner = _components(n, table)
    initial = owner.copy()
    paths = []
    for outer, inner in ((0, 1), (3, 2)):
        next_wire = dict(table[inner])
        for i, a in table[outer]:
            if a not in next_wire:
                continue
            j = next_wire[a]
            paths.append((outer, i, a, j))
            if (
                initial[a] is None
                and initial[i] is not None
                and initial[i] == initial[j]
            ):
                if owner[a] not in (None, initial[i]):
                    raise ArithmeticError("conflicting identity assignments")
                owner[a] = initial[i]

    borrowed = [[] for _ in cores]
    idle = []
    for a, block in enumerate(owner):
        if block is None:
            idle.append(a)
        elif initial[a] is None:
            borrowed[block].append(a)

    kept = [[] for _ in table]
    busy = [set() for _ in table]
    unused = crossing = 0
    for k, layer in enumerate(table):
        for i, j in layer:
            if owner[i] is None or owner[j] is None:
                unused += 1
            elif owner[i] != owner[j]:
                crossing += 1
            else:
                kept[k].append((i, j))
                busy[k].update((i, j))

    returns = []
    for outer, i, a, j in paths:
        if owner[i] is None or owner[i] != owner[j] or owner[i] == owner[a]:
            continue
        if owner[a] is None:
            raise ArithmeticError("unassigned relay")
        default = 1 if outer == 0 else 2
        dest = 3 - default if i in busy[default] else default
        kept[dest].append((i, j))
        returns.append((outer, i, a, j, dest))
    if 2 * len(returns) > crossing:
        raise ArithmeticError("invalid crossing count")
    output = tuple(map(tuple, _normalize(n, kept)))
    return Factorization(
        output,
        cores,
        tuple(map(tuple, borrowed)),
        tuple(idle),
        2 * len(common),
        unused,
        crossing,
        tuple(returns),
    )
