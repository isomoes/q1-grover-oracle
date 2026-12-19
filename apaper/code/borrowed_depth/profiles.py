"""Small certificates for the block witnesses in the exact width profile."""

from itertools import islice, product

from propagate import expected
from refine import inner, matchings, pairs_at, row
from saturated import shifted
from width import apply, assignments, dual, replay, report, require, unit


def witnesses():
    yield 1, ((),) * 5, ((),) * 4
    yield 12, *shifted(4, 3, 0)
    for n, r, first, u, v, last in (
        (5, 1, ((1, 2), (3, 4)), ((0, 3), (2, 4)), ((2, 1), (4, 3)), ((3, 0), (2, 4))),
        (6, 1, ((1, 5), (2, 4)), ((0, 2), (4, 3)), ((3, 1), (2, 5)), ((4, 0), (5, 3))),
        (
            8,
            2,
            ((2, 7), (6, 3), (4, 5)),
            ((0, 4), (1, 5), (7, 6)),
            ((5, 2), (6, 3), (7, 4)),
            ((4, 0), (1, 7), (6, 5)),
        ),
    ):
        direct = tuple((i, r + i) for i in range(r))
        put = tuple((i, n + i) for i in range(r))
        send = tuple((n + i, r + i) for i in range(r))
        yield (
            n,
            (first, u, direct, v, last),
            (first + put, u + send, v + put, last + send),
        )
    for r, c in ((3, 0), (4, 1), (5, 0)):
        yield 3 * r, *shifted(r, r - 1, c)


def board(start, profile):
    a = [row(start, j, s) for j, s in enumerate(profile)]
    return a, {f for f, _ in a}, {h for _, h in a}


def meet(a, b):
    for (f, h), (g, k) in zip(a[0], b[0], strict=True):
        x, y = f ^ g, h ^ k
        if x and y and not ((x in a[1] and y in b[2]) or (x in b[1] and y in a[2])):
            return False
    return True


def profile(n, data, word, control):
    r = len(data[2])
    m, h = apply(n, data), dual(n, data)
    require(apply(n + r, word) == m + unit(n + r)[n:], "construction")
    replay(m, 0, data)
    replay(m, r, word)
    start = list(zip(unit(n), unit(n), strict=True))
    end = list(zip(m, h, strict=True))
    p, q = expected(n, *word[:2]), expected(n, *word[:1:-1])
    witness = tuple(
        zip(*[(x, y, u, v) for (x, u, _), (y, v, _) in zip(p, q, strict=True)])
    )
    front = back = [{s for s in range(-n, n + 1) if abs(s) != j + 1} for j in range(n)]
    rounds = []
    for _ in range(20):
        pairs = [list(pairs_at(start, end, j, front, back)) for j in range(n)]
        require(all((p[j][0], q[j][0]) in pairs[j] for j in range(n)), "outer lost")
        a = [{s for s, _ in items} for items in pairs]
        b = [{t for _, t in items} for items in pairs]
        if (a, b) == (front, back):
            break
        rounds.append([list(map(sorted, a)), list(map(sorted, b))])
        front, back = a, b
    left, right = (list(islice(matchings(d), 10001)) for d in (front, back))
    require(
        max(len(left), len(right)) <= 10000 and len(left) * len(right) <= 10**7, "limit"
    )
    ltab = [(l, board(start, l)) for l in left]
    rtab = [(last, board(end, last)) for last in right]
    found, solutions = [], []
    for (l, a), (last, b) in product(ltab, rtab):
        if not meet(a, b):
            continue
        sizes, dom = inner(start, end, l, last)
        found.append(dict(left=l, right=last, sizes=sizes, remaining=dom))
        for u, v in assignments(dom):
            solutions.append((l, last, u, v))
    require(witness in solutions, "lost witness")
    empty = any(all(abs(c) <= n for c in u + v) for _, _, u, v in solutions)
    forced = bool(r) and solutions == [witness]
    if control:
        require(empty and not forced, "negative control")
    else:
        require(forced, "different from original", n, len(solutions))
    report(
        n=n,
        r=r,
        control=control,
        forced=forced,
        direct=empty,
        rows=m,
        dual=h,
        data=data,
        borrowed=word,
        rounds=rounds,
        matchings=[len(left), len(right)],
        outer=found,
        solutions=solutions,
    )


if __name__ == "__main__":
    for case, witness in enumerate(witnesses()):
        profile(*witness, control=case < 2)
