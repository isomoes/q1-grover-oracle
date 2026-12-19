"""Plan the order and check the enumeration for Prefix.lean."""

from itertools import combinations

from extend import inputs
from propagate import opposite
from refine import matchings
from screen import domains, profile
from width import dual, report, require, unit


def fill(d, todo, later=(), a=None):
    if a is None:
        a = (0,) * len(d)
    if not todo:
        yield a
        return
    i, tail = todo[0], todo[1:]
    if a[i]:
        yield from fill(d, tail, later, a)
        return
    for s in sorted(d[i]):
        if not s:
            yield from fill(d, tail, later, a)
            continue
        j, t = abs(s) - 1, opposite(i, s)
        if ((a[j] == 0 and j in tail + later) or a[j] == t) and t in d[j]:
            q = list(a)
            q[i], q[j] = s, t
            yield from fill(d, tail, later, tuple(q))


def register(n, m, word):
    a = list(zip(unit(n), unit(n), strict=True))
    b = list(zip(m, dual(n, word), strict=True))
    w = tuple(profile(n, layer) for layer in word)
    _, u, v, opts = domains(a, b, w)
    order = tuple(sorted(range(n), key=lambda i: len(u[i])))
    z = tuple(sorted(range(n), key=lambda i: len(v[i])))
    left = list(fill(u, order))
    require(sorted(left) == sorted(matchings(u)) and len(set(left)) == len(left), n)
    counts = {}
    for l in left:
        d = [[q for p, q in row if p == l[i]] for i, row in enumerate(opts)]
        right = list(fill(d, z))
        require(
            sorted(right) == sorted(matchings(d)) and len(set(right)) == len(right),
            n,
            l,
        )
        if l == w[0]:
            require(w[-1] in right, n, l)
        counts[l] = len(right)
    require(w[0] in counts, n)
    return u, order, z, counts


def choose(n, u, order, counts):
    if n <= 2:
        return order[:1]
    choices = []
    for size in (2, 3, 4):
        for xs in combinations(order, size):
            by_group = {}
            for l, cost in counts.items():
                key = tuple(l[i] for i in xs)
                fronts, pairs = by_group.get(key, (0, 0))
                by_group[key] = fronts + 1, pairs + cost
            worst = max(p + 2 * f for f, p in by_group.values())
            if worst <= 120:
                ys = tuple(i for i in order if i not in xs)
                choices.append((sum(1 for _ in fill(u, xs, ys)), worst, xs))
    require(choices, "no small partition")
    return min(choices)[-1]


def plan(n, m, word, expected=None):
    u, order, zs, counts = register(n, m, word)
    xs = choose(n, u, order, counts)
    ys = tuple(i for i in order if i not in xs)
    bins = []
    keys = []
    for a in fill(u, xs, ys):
        matches = list(fill(u, ys, a=a))
        keys.extend(matches)
        bins.append((len(matches), sum(counts[l] for l in matches)))
    require(sorted(keys) == sorted(counts), n)
    total = len(counts), sum(counts.values())
    require(expected is None or total == expected, n)
    return dict(n=n, xs=xs, ys=ys, zs=zs, total=total, bins=bins)


def target(n):
    ((_, _, m, word),) = (r for r in inputs() if r[:2] == (n, 0))
    return plan(n, m, word, {8: (275, 1010), 9: (747, 4726)}[n])


if __name__ == "__main__":
    g = ((0, 1),)
    report(**plan(1, (1,), ((),) * 4, (1, 1)))
    report(**plan(2, (1, 3), (g, (), (), ()), (3, 8)))
    report(**plan(2, (1, 2), (g, g, (), ()), (3, 9)))
    for n in (8, 9):
        report(**target(n))
