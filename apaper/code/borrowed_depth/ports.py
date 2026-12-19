"""Two-relay resynthesis on an embedded block with some ports reserved."""

from itertools import groupby, product

from width import act, apply, matchings, perfect, replay, report, require, unit


def occupied(layer):
    return {i for g in layer for i in g}


def cases(extra):
    a = (2, 3, 4, 5)
    b = (0, 1, 6 if extra else 5, 4)
    choices = perfect if extra else matchings
    for l, r in product(choices(a), choices(b)):
        left = tuple(sorted(set(a) - occupied(l))) if not extra else (6,)
        right = tuple(sorted(set(b) - occupied(r))) if not extra else (5,)
        yield left, right, l, r


def layer(n, forbidden):
    """Separate the identity action from a list of disjoint row updates."""
    return list(matchings(tuple(i for i in range(n) if i not in forbidden)))


def front(n, first, second):
    index = {}
    for l in first:
        rows = act(unit(n), l)
        for u in second:
            current = list(rows)
            for i, j in u:
                current[j] ^= rows[i]
            index.setdefault(bytes(current), (l, u))
    return index


def meet(target, index, third, last):
    for r in last:
        rows = act(target, r)
        for v in third:
            current = list(rows)
            for i, j in v:
                current[j] ^= rows[i]
            answer = index.get(bytes(current))
            if answer is not None:
                return *answer, v, r
    return None


def run(extra):
    n = 8 if extra else 7
    u, e, v = ((0, 4), (1, 5)), ((0, 2), (1, 3)), ((6 if extra else 5, 2), (4, 3))
    fu = (6,) if extra else ()
    fv = (5,) if extra else ()
    second, third = layer(n, fu), layer(n, fv)
    entries = sorted(cases(extra), key=lambda item: (-len(item[0]), item))
    require(len(entries) == (144 if extra else 625), "case count")
    for left, group in groupby(entries, lambda item: item[0]):
        index = front(n, layer(n, left), second)
        for _, right, l, r in group:
            target = apply(n, (l, u, e, v, r))
            answer = meet(target, index, third, layer(n, right))
            if answer is not None:
                require(apply(n, answer) == target, "matrix")
                require(sum(map(len, answer)) <= 12 + len(l) + len(r), "gate cap")
                for m, reserved in zip(answer, (left, fu, fv, right), strict=True):
                    require(occupied(m).isdisjoint(reserved), "port used")
                replay(target[:-1], 1, answer)
            elif not extra:
                require(left or right, "missing six-wire case")
            report(extra=extra, l=l, r=r, left=left, right=right, result=answer)
        del index


if __name__ == "__main__":
    locked = layer(3, (1, 2))
    initial = front(3, locked, locked)
    require(meet(unit(3), initial, locked, locked) == ((),) * 4)
    require(meet((1, 3, 4), initial, locked, locked) is None)
    run(False)
    run(True)
