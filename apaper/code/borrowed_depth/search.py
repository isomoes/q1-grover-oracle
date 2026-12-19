"""Look for a four-layer CNOT circuit which needs five without a borrowed wire."""

import json


def record(**row):
    print(json.dumps(row, separators=(",", ":")), flush=True)


def layers(wires):
    """The first wire is idle or paired with exactly one later wire."""
    if not wires:
        yield ()
        return
    u, rest = wires[0], wires[1:]
    yield from layers(rest)
    for i, v in enumerate(rest):
        for tail in layers(rest[:i] + rest[i + 1 :]):
            yield ((u, v),) + tail
            yield ((v, u),) + tail


def identity(n):
    return tuple(1 << i for i in range(n))


def step(rows, layer):
    ans = list(rows)
    for control, target in layer:
        ans[target] ^= rows[control]
    return tuple(ans)


def matrix(n, circuit):
    rows = identity(n)
    for layer in circuit:
        rows = step(rows, layer)
    return rows


def replay(target, circuit, *, borrowed=False, clean=False):
    """Check matching constraints and all inputs by gate-level bit simulation."""
    n = len(target)
    width = n + (borrowed or clean)
    for layer in circuit:
        used = set()
        for gate in layer:
            for wire in gate:
                if wire in used or not 0 <= wire < width:
                    raise ValueError(("invalid layer", layer, width))
                used.add(wire)
    for x in range(1 << (n if clean else width)):
        y = x
        for layer in circuit:
            for i, j in layer:
                if y & (1 << i):
                    y ^= 1 << j
        want = sum(((row & x).bit_count() % 2) << i for i, row in enumerate(target))
        if y != want | (x & (1 << n)):
            return False
    return True


def two_layers(n, options):
    result = {}
    for first in options:
        once = step(identity(n), first)
        for second in options:
            result[step(once, second)] = (first, second)
    return result


def meet(target, options, two):
    """Try all inverse two-layer suffixes. No candidate constraints apply."""
    for last in options:
        before = step(target, last)
        for third in options:
            first_half = two.get(step(before, third))
            if first_half is not None:
                word = first_half + (third, last)
                if not replay(target, word):
                    raise ValueError(("bad intersection", target, word))
                return word
    return None


def controls():
    small = list(layers((0, 1)))
    swap = (2, 1)
    two = two_layers(2, small)
    if swap in two or not any(step(swap, l) in two for l in small):
        raise ValueError("SWAP depth")
    # Qin et al., arXiv:2611.40889v1, Example 4.3; indices shifted down by 1.
    goal = (1, 19, 25, 13, 3)
    clean = (
        ((0, 5), (4, 1), (2, 3)),
        ((0, 1), (4, 2), (5, 3)),
        ((0, 5), (1, 4), (3, 2)),
    )
    options = list(layers(tuple(range(5))))
    two = two_layers(5, options)
    three = {step(rows, layer) for rows in two for layer in options}
    sizes = (len(options), len(two), len(three))
    if sizes != (81, 4211, 123781) or goal in three or not meet(goal, options, two):
        raise ValueError(("P47 data depth", sizes))
    if not replay(goal, clean, clean=True) or replay(goal, clean, borrowed=True):
        raise ValueError("P47 clean and borrowed tests")
    record(controls="passed", swap_depth=3, p47_counts=sizes, p47_data_depth=4)


def candidates(n):
    # The data layers are ordered outer left, inner left, inner right, outer right.
    limit = {6: 128, 7: 12}.get(n)
    tail = tuple((i, i + 1) for i in range(3, n - 1, 2))
    first = [((1, 2),) + tail, ((2, 1),) + tail]
    branches = [first]
    for free, role in ((0, 0), (1, 1), (0, None)):
        available = (free,) + tuple(range(2, n))
        branches.append(
            [
                layer
                for layer in layers(available)
                if len(layer) == len(available) // 2
                and any((free in g if role is None else g[role] == free) for g in layer)
            ]
        )
    count = 1
    for group in branches:
        count *= len(group)
    take = min(count, limit) if limit else count
    for j in range(take):
        index = j * count // take
        position = index
        word = []
        for group in reversed(branches):
            position, k = divmod(position, len(group))
            word.append(group[k])
        l1, l2, l3, l4 = reversed(word)
        data = (l1, l2, ((0, 1),), l3, l4)
        anc = tuple(
            layer + (gate,)
            for layer, gate in zip(
                (l1, l2, l3, l4), ((0, n), (n, 1), (0, n), (n, 1)), strict=True
            )
        )
        yield index, data, anc


def search(n):
    options = list(layers(tuple(range(n))))
    two = two_layers(n, options)
    seen = set()
    stats = dict(n=n, layers=len(options), two_layers=len(two))
    tested = 0
    for index, data, anc in candidates(n):
        goal = matrix(n, data)
        if (
            matrix(n + 1, anc) != goal + (1 << n,)
            or not replay(goal, data)
            or not replay(goal, anc, borrowed=True)
        ):
            raise ValueError(("invalid candidate", n, index, goal, data, anc))
        tested += 1
        if goal in seen:
            continue
        seen.add(goal)
        if meet(goal, options, two) is None:
            record(
                **stats,
                tested=tested,
                distinct=len(seen),
                index=index,
                rows=goal,
                data=data,
                borrowed=anc,
                suffixes=len(options) ** 2,
                hits=0,
            )
            return True
    record(**stats, tested=tested, distinct=len(seen), all_matched=True)
    return False


if __name__ == "__main__":
    controls()
    for width in range(3, 8):
        if search(width):
            break
