"""Test whether one borrowed wire can reduce gate count at the same deadline.

The driver supplies the parent source directory on PYTHONPATH. The candidate
conditions appear in borrowed-tradeoff.md. Only generation uses a relay.
"""

from itertools import permutations, product
import sys

import regional
from width import act, apply, matchings, replay, report, require, unit


PARTS = 32
WIRE = frozenset(range(8))
DIRECT = ((0, 1),)


def touch(layer):
    return frozenset(w for edge in layer for w in edge)


def ordered(layer):
    return tuple(sorted(layer))


def expand(data, wire=8):
    left, u, e, v, right = data
    require(e == DIRECT, data)
    send, receive = ((0, wire),), ((wire, 1),)
    return left + send, u + receive, v + send, right + receive


def control():
    regional.controls(False)
    data = (
        ((1, 5), (2, 4), (6, 7)),
        ((0, 2), (4, 3)),
        DIRECT,
        ((3, 1), (2, 5)),
        ((4, 0), (5, 3)),
    )
    for spare in (False, True):
        test = (data[0][:2], *data[1:]) if spare else data
        cost = 12 if spare else 13
        m = apply(8, test)
        replay(m, 1, expand(test))
        if spare:
            replay(m, 0, expand(test, 6))
        answer = regional.solve(8, test, 16)
        require((answer is not None) == spare, spare, answer)
        if not spare:
            require(regional.solve(9, test, cost - 1) is None, "13-gate lower")
        else:
            require(regional.solve(8, test, cost) is not None, "12-gate upper")
        report(spare=spare, cost=cost, matrix=m, pure=answer)
    for n in range(5):
        layers = list(matchings(range(n)))
        states = {unit(n): (0, ())}
        for _ in range(4):
            nxt = {}
            for m, (cost, word) in states.items():
                for layer in layers:
                    after = act(m, layer)
                    if after not in nxt or cost + len(layer) < nxt[after][0]:
                        nxt[after] = cost + len(layer), word + (layer,)
            states = nxt
        require(len(states) == [1, 1, 6, 142, 13134][n], n, len(states))
        histogram = [0] * (4 * (n // 2) + 1)
        for m, (cost, word) in states.items():
            require(regional.solve(n, word, cost) is not None, n, m, cost)
            if cost:
                require(regional.solve(n, word, cost - 1) is None, n, m, cost)
            histogram[cost] += 1
        report(n=n, states=len(states), costs=histogram, below=len(states) - 1)


def move(layer, names, reverse):
    if reverse:
        return ordered((names[j], names[i]) for i, j in layer)
    return ordered((names[i], names[j]) for i, j in layer)


def transform(pair, symmetry):
    names, reverse = symmetry
    first, last = pair[::-1] if reverse else pair
    return move(first, names, reverse), move(last, names, reverse)


def middle():
    # U fixes 0 -> 2, omits 1 and must use 3. V is the reflected case.
    options = []
    for edge, idle, must in (((0, 2), 1, 3), ((3, 1), 0, 2)):
        layers = (
            ordered((edge, *rest))
            for rest in matchings(sorted(WIRE - {*edge, idle}))
            if must in touch(rest)
        )
        options.append(sorted(layers))
    require([len(o) for o in options] == [56, 56], "middle choices")
    group = [
        (base + tail, swap)
        for base, swap in (((0, 1, 2, 3), False), ((1, 0, 3, 2), True))
        for tail in permutations(range(4, 8))
    ]
    seen = set()
    for pair in product(*options):
        if pair in seen or set(pair[0]).intersection(pair[1]):
            continue
        images = [transform(pair, t) for t in group]
        require(min(images) == pair, pair)
        seen.update(images)
        stabilizer = [t for t, p in zip(group, images, strict=True) if p == pair]
        require(len(stabilizer) * len(set(images)) == 48, pair)
        yield pair, stabilizer[1:]
    require(
        len(seen) == sum(not set(u).intersection(v) for u, v in product(*options)),
        "coverage",
    )


def mate(edges, i):
    return next(a ^ b ^ i for a, b in edges if i in (a, b))


def outer(first, u, v):
    a, b = mate(u, 3), mate(v, 2)
    t = touch(u) | touch(v)
    if first:
        idle, need, one, extra, neighbor = 0, {1, 2}, {3, a}, {b} - touch(u), u
    else:
        idle, need, one, extra, neighbor = 1, {0, 3}, {2, b}, {a} - touch(v), v
    result = {2: [], 3: []}
    for layer in matchings(sorted(WIRE - {idle})):
        used = touch(layer)
        if not (need | extra) <= used or not one & used:
            continue
        if set(layer).intersection(neighbor):
            continue
        if not all(mate(layer, i) in t - need for i in need):
            continue
        result[len(layer)].append((ordered(layer), used))
    return {n: sorted(lst) for n, lst in result.items()}


def groups():
    for index, ((u, v), other) in enumerate(middle()):
        left, right = outer(True, u, v), outer(False, u, v)
        for g, size in product((14, 15, 13), (2, 3)):
            last = g - 4 - len(u) - len(v) - size
            if last not in right or not right[last]:
                continue
            for l, used in left[size]:
                needed = WIRE - touch(u) - touch(v) - used
                yield index, g, l, u, v, needed, right[last], other


def search(part):
    totals = {g: [0, 0, 0] for g in (13, 14, 15)}
    samples = set()
    processed = 0
    for serial, (index, g, l, u, v, needed, last, other) in enumerate(groups()):
        if serial % PARTS != part:
            continue
        processed += 1
        for r, busy in last:
            if not needed <= busy or any(transform((l, r), t) < (l, r) for t in other):
                continue
            data = l, u, DIRECT, v, r
            if index not in samples:
                word = expand(data)
                m = apply(8, data)
                require(apply(9, word) == m + (256,) and sum(map(len, word)) == g, data)
                replay(m, 1, word)
                samples.add(index)
                report(first=index, serial=serial, cap=g, matrix=m, four=word)
            # All four-layer schedules on eight wires have at most 16 gates.
            pure = regional.solve(8, data, 16)
            if pure is None:
                totals[g][0] += 1
            elif sum(map(len, pure)) <= g or regional.solve(8, data, g) is not None:
                totals[g][1] += 1
            else:
                totals[g][2] += 1
                m = apply(8, data)
                replay(m, 0, pure)
                replay(m, 1, expand(data))
                report(
                    candidate=index,
                    serial=serial,
                    cap=g,
                    matrix=m,
                    four=expand(data),
                    pure=pure,
                )
                report(part=part, processed=processed, complete=False, totals=totals)
                return
    report(
        part=part, processed=processed, groups=serial + 1, complete=True, totals=totals
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["control"]:
        control()
    else:
        part = int(sys.argv[1])
        require(0 <= part < PARTS, part)
        search(part)
