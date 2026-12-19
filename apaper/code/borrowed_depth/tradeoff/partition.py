"""Bounded planning pass for splitting the two pure-register proofs."""

from extend import inputs
from refine import agrees, matchings, pairs_at
from screen import domains, profile
from width import dual, report, require, unit


def branches(a, b, u, v, opts, i):
    for s, t in opts[i]:
        left, right = (
            [{p for p in row if agrees(i, c, j, p)} for j, row in enumerate(rows)]
            for rows, c in ((u, s), (v, t))
        )
        history = []
        while True:
            choices = [sorted(pairs_at(a, b, j, left, right)) for j in range(len(a))]
            x = [{p for p, _ in ps} for ps in choices]
            y = [{q for _, q in ps} for ps in choices]
            if (x, y) == (left, right):
                break
            history.append((list(map(sorted, x)), list(map(sorted, y))))
            left, right = x, y
        yield (s, t), history, left, right, choices


def outer(left, opts):
    for l in matchings(left):
        v = [[q for p, q in row if p == l[i]] for i, row in enumerate(opts)]
        for r in matchings(v):
            yield l, r


def plan(n, m, word, count=None):
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(m, dual(n, word), strict=True))
    w = tuple(profile(n, layer) for layer in word)
    original = w[0], w[-1]
    _, u, v, opts = domains(start, end, w)
    pairs = set(outer(u, opts))
    require(original in pairs and (count is None or len(pairs) == count), n)
    for i, row in enumerate(opts):
        if len(row) > 15:
            continue
        results = []
        seen = set()
        for (s, t), history, x, y, choices in branches(start, end, u, v, opts, i):
            before = {(l, r) for l, r in pairs if (l[i], r[i]) == (s, t)}
            after = set(outer(x, choices))
            require(after <= before and not seen.intersection(before), n, i, s, t)
            seen.update(before)
            require((original in before) == (original in after), n, i, s, t)
            product = sum(1 for _ in matchings(x)) * sum(1 for _ in matchings(y))
            results.append([s, t, len(before), len(history), product, len(after)])
        require(seen == pairs, n, i)
        report(
            n=n,
            site=i,
            total=len(pairs),
            branches=results,
            witness=[p[i] for p in original],
        )


if __name__ == "__main__":
    g = ((0, 1),)
    plan(1, (1,), ((),) * 4)
    plan(2, (1, 3), (g, (), (), ()))
    plan(2, (1, 2), (g, g, (), ()))
    for n, k, m, word in inputs():
        if k == 0:
            plan(n, m, word, {8: 1010, 9: 4726}[n])
