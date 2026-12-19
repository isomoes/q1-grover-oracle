"""Keep the two outer ports coupled during the local necessary-condition test."""

from extend import inputs
from partition import outer
from refine import agrees, row
from screen import domains, profile
from width import dual, report, require, unit


def keep(a, b, options, i, s, t, masks):
    front = [set(), set()]
    back = [set(), set()]
    for j, choices in enumerate(options):
        possible = False
        for p, q in choices:
            if agrees(i, s, j, p) and agrees(i, t, j, q):
                possible = True
                if not masks:
                    break
                for side, board, status in ((front, a, p), (back, b, q)):
                    for d, c in enumerate(row(board, j, status)):
                        side[d].add(c)
        if not possible:
            return False
    if not masks:
        return True
    x, y = row(a, i, s)
    z, w = row(b, i, t)
    return (
        x == z
        or y == w
        or (x ^ z in front[0] and y ^ w in back[1])
        or (x ^ z in back[0] and y ^ w in front[1])
    )


def tighten(a, b, options, masks):
    history = []
    while True:
        smaller = [
            [(s, t) for s, t in choices if keep(a, b, options, i, s, t, masks)]
            for i, choices in enumerate(options)
        ]
        if smaller == options:
            return history
        history.append(smaller)
        options = smaller


def left_domain(options):
    return [sorted({p for p, _ in choices}) for choices in options]


def plan(n, m, word):
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(m, dual(n, word), strict=True))
    w = tuple(profile(n, layer) for layer in word)
    _, u, _, opts = domains(start, end, w)
    original = set(outer(u, opts))
    for masks in (False, True):
        counts = []
        prev = original
        for step in tighten(start, end, opts, masks):
            pairs = set(outer(left_domain(step), step))
            require((w[0], w[-1]) in pairs and pairs <= prev, n)
            counts.append([sum(map(len, step)), len(pairs)])
            prev = pairs
        report(n=n, masks=masks, total=len(original), counts=counts)


if __name__ == "__main__":
    g = ((0, 1),)
    plan(1, (1,), ((),) * 4)
    plan(2, (1, 3), (g, (), (), ()))
    plan(2, (1, 2), (g, g, (), ()))
    for n, k, m, word in inputs():
        if k == 0:
            plan(n, m, word)
