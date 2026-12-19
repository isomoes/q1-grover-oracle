"""Search the two inner profiles site by site, keeping both row directions."""

from itertools import product
import json
from pathlib import Path
import sys

from catalog import check, log, matchings, replay, step


def effect(x, layer):
    return step(x[0], layer), step(x[1], ((j, i) for i, j in layer))


def board(n):
    return (tuple(1 << i for i in range(n)),) * 2


def walk(n, word):
    x = board(n)
    for layer in word:
        x = effect(x, layer)
    for i, j in product(range(n), repeat=2):
        check((x[0][i] & x[1][j]).bit_count() % 2 == (i == j), "dual", word)
    return x


def profiles(x, l):
    n = len(x[0])
    rows = effect(x, l)
    free = set(range(n)) - {i for gate in l for i in gate}
    double = [{a ^ b for a in (0, *v) for b in (0, *v)} for v in rows]
    ports = []
    for j in range(n):
        f, h = rows[0][j], rows[1][j]
        choices = [((f, h), -1, ())]
        for i in range(n):
            if i != j or i in free:
                a, b = rows[0][i], rows[1][i]
                choices.append(((f ^ a, h), i, (a, b ^ h)))
                choices.append(((f, h ^ b), i, (a ^ f, b)))
        ports.append(choices)
    return rows, free, double, ports


def domain(left, right, j):
    for a, b in product(left[3][j], right[3][j]):
        f, h = a[0][0] ^ b[0][0], a[0][1] ^ b[0][1]
        if (not f or not h) and all(
            f in p[2][0] and h in p[2][1] for p in (left, right)
        ):
            yield a, b


def forced(free, current):
    used = []
    for _, i, partner in current:
        if i == -1 or i >= len(current) or current[i][0] == partner:
            continue
        if i not in free:
            return None
        used.append(i)
    return used


def check_side(side, chosen, delta):
    rows, free = side[:2]
    used = forced(free, chosen)
    if used is None:
        return False, False
    distinct = len(set(used)) == len(used)
    for t in (0, 1):
        pool = {v[t] for v, _, _ in chosen} | set(rows[t]) | {0}
        for k in free - set(used):
            pool.update(rows[t][k] ^ v for v in rows[t])
        if not delta[t] <= pool:
            return False, distinct
    return True, distinct


def test(a, b, p, q):
    delta = [{v[0][t] ^ w[0][t] for v, w in zip(p, q)} for t in (0, 1)]
    x, u = check_side(a, p, delta)
    y, v = check_side(b, q, delta)
    return x and y, u and v


def visit(a, b, ds, counts, p=(), q=()):
    j = len(p)
    counts[j] += 1
    if j == len(ds):
        ok, distinct = test(a, b, p, q)
        counts[-3] += distinct
        counts[-2] += ok
        counts[-1] += ok and distinct
        return
    for u, v in ds[j]:
        if forced(a[1], p + (u,)) is None or forced(b[1], q + (v,)) is None:
            continue
        visit(a, b, ds, counts, p + (u,), q + (v,))


def controls():
    for w in (
        ((),) * 5,
        (((2, 3),), ((3, 2),), ((2, 3),), (), ()),
        (((0, 1), (2, 3)), ((1, 2),), ((3, 0),), ((1, 3), (2, 0)), ((0, 1),)),
    ):
        left = profiles(board(4), w[0])
        right = profiles(walk(4, w), w[-1])
        x, y = effect(left[0], w[1]), effect(right[0], w[-2])
        check(effect(x, w[2]) == y, w)
        p, q = [], []
        for i in range(4):
            hit = [
                (s, t)
                for s, t in domain(left, right, i)
                if s[0] == (x[0][i], x[1][i]) and t[0] == (y[0][i], y[1][i])
            ]
            check(len(hit) == 1, w, i)
            p.append(hit[0][0])
            q.append(hit[0][1])
        check(test(left, right, p, q) == (True, True), w)


def main(path):
    controls()
    cases = [json.loads(line) for line in Path(path).read_text().splitlines()]
    for case in (c for c in cases if "rows" in c):
        n, w = case["n"], case["witness"]
        layers = tuple(matchings(list(range(n))))
        target = walk(n, w)
        check(list(target[0]) == case["rows"] and len(w) == 6, case)
        replay(target[0], w)
        left = [profiles(board(n), l) for l in layers]
        right = [profiles(target, r) for r in layers]
        check(len(layers) == {3: 7, 4: 25}[n], n)
        counts = [0] * (n + 4)
        for a, b in product(left, right):
            ds = [list(domain(a, b, j)) for j in range(n)]
            if all(ds):
                visit(a, b, ds, counts)
        log(
            rows=target[0],
            dual=target[1],
            outer=len(layers) ** 2,
            prefixes=counts[:-3],
            distinct=counts[-3],
            wide=counts[-2],
            both=counts[-1],
        )


if __name__ == "__main__":
    main(sys.argv[1])
