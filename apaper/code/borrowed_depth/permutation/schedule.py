"""All-to-all CNOT schedules for a permutation of fixed wire positions.

p[i] is the input copied to output i. Each layer contains (control, target)
pairs. The two reflections are the known construction of Moore and Nilsson;
the exact depth proof is in Q1Grover/Permutation/Depth.lean.
"""


def synthesize(p: list[int] | tuple[int, ...]) -> tuple:
    """Return a minimum-depth and minimum-CNOT schedule, using no extra wires."""
    if type(p) is not tuple and type(p) is not list:
        raise ValueError("expected a list or tuple of wire labels")
    p = tuple(p)
    n = len(p)
    if any(type(i) is not int or not 0 <= i < n for i in p) or len(set(p)) != n:
        raise ValueError("expected a permutation of 0 through n-1")

    # On each cycle, p advances the index by one. With output-to-input
    # labels the first round is evaluated at the index of the second.
    rounds = ([], [])
    seen = [False] * n
    for start in range(n):
        if seen[start]:
            continue
        cycle = []
        i = start
        while not seen[i]:
            cycle.append(i)
            seen[i] = True
            i = p[i]
        for j, site in enumerate(cycle):
            for swaps, offset in zip(rounds, (1, 0)):
                mate = cycle[(offset - j) % len(cycle)]
                if site < mate:
                    swaps.append((site, mate))

    result = []
    for swaps in rounds:
        if swaps:
            forward = tuple(swaps)
            result.extend((forward, tuple((j, i) for i, j in swaps), forward))
    return tuple(result)
