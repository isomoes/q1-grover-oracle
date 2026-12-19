"""Necessary middle-layer conditions from both ends of a five-layer circuit."""

from itertools import product
import json
from math import comb, factorial
from pathlib import Path
import sys

from catalog import check, log, matchings, replay, step


N = 4
DATA = tuple(range(N))
UNIT = tuple(1 << i for i in DATA)
LAYERS = tuple(matchings(DATA))


def unused(layer):
    used = {x for gate in layer for x in gate}
    return tuple(i for i in DATA if i not in used)


def dual(layer):
    return tuple((b, a) for a, b in layer)


def walk(word, start=UNIT):
    for layer in word:
        start = step(start, layer)
    return start


def inputs(rows, witness):
    check(rows == walk(witness), rows)
    h = walk(map(dual, witness))
    for i, j in product(DATA, repeat=2):
        check((rows[i] & h[j]).bit_count() % 2 == (i == j), i, j)
    return rows, h


def routes(first, second):
    """One start site, stop site and row direction per external path."""
    if not first:
        yield ()
        return
    i = first[0]
    yield from routes(first[1:], second)
    for k, j in enumerate(second):
        for rest in routes(first[1:], second[:k] + second[k + 1 :]):
            yield ((i, j, 0),) + rest
            yield ((i, j, 1),) + rest


def patterns():
    for a, b in product(LAYERS, repeat=2):
        left, right = unused(a), unused(b)
        ways = list(routes(left, right))
        m, n = len(left), len(right)
        check(
            len(ways)
            == len(set(ways))
            == sum(
                comb(m, k) * comb(n, k) * factorial(k) * 2**k
                for k in range(min(m, n) + 1)
            ),
            a,
            b,
        )
        for paths in ways:
            yield a, b, paths


def observe(state, pattern):
    a, b, paths = pattern
    f, h = state
    after = step(f, a), step(h, dual(a))
    board = list(step(after[0], b)), list(step(after[1], dual(b)))
    start = set(unused(a))
    stop = set(unused(b))
    pool = set(), set()
    for i, j, t in paths:
        start.remove(i)
        stop.remove(j)
        board[t][j] ^= state[t][i]
        pool[t].add(state[t][i])
        pool[1 - t].add(after[1 - t][j])
    for t in (0, 1):
        outside = {state[t][i] for i in start} | {0}
        sources = outside | {after[t][j] for j in stop}
        pool[t].update(x ^ y for x in outside for y in sources)
    return (tuple(board[0]), tuple(board[1])), pool


def moves(left, right):
    """Which internal middle matchings have support for remaining changes?"""
    a, pool = left
    b, other = right
    mandatory = set()
    for i in DATA:
        if a[0][i] != b[0][i] and a[1][i] != b[1][i]:
            return
        for t in (0, 1):
            change = a[t][i] ^ b[t][i]
            if change and (change not in pool[t] or change not in other[t]):
                mandatory.add(i)
    for layer in LAYERS:
        if mandatory.intersection(unused(layer)):
            continue
        if all(
            a[0][i] == b[0][i]
            and a[1][j] == b[1][j]
            and a[0][j] ^ a[0][i] == b[0][j]
            and a[1][i] ^ a[1][j] == b[1][i]
            for i, j in layer
        ):
            yield layer


def keys(board):
    for fields in product((0, 1), repeat=N):
        yield fields, tuple(board[fields[i]][i] for i in DATA)


def pairs(left, right):
    index = {}
    for i, (board, _) in enumerate(left):
        for k in keys(board):
            index.setdefault(k, []).append(i)
    for j, (board, _) in enumerate(right):
        found = set()
        for k in keys(board):
            found.update(index.get(k, ()))
        for i in sorted(found):
            yield i, j


def extract(layers):
    a, b = layers
    inner = [tuple((i, j) for i, j in g if max(i, j) < N) for g in layers]
    paths = []
    for t, (l, r) in enumerate(((a, b), (dual(a), dual(b)))):
        for i, v in l:
            for w, j in r:
                if i < N <= v == w and j < N:
                    paths.append((i, j, t))
    return *inner, tuple(sorted(paths))


def controls():
    check(len(LAYERS) == 25, "layers")
    relay = (((0, 4),), ((4, 1),)) * 2
    swap = (((0, 1),), ((1, 0),), ((0, 1),))
    full = (
        ((0, 1), (2, 3)),
        ((1, 2),),
        ((3, 0),),
        ((1, 3), (2, 0)),
        ((0, 1),),
    )
    for word in (
        ((),) * 5,
        ((),) + swap + ((),),
        relay + ((),),
        ((),) + relay[::-1],
        ((),) + tuple(map(dual, relay)),
        tuple(map(dual, relay[::-1])) + ((),),
        full,
    ):
        height = N + int(any(max(gate) == N for layer in word for gate in layer))
        start = tuple(1 << i for i in range(height))
        rows = walk(word, start)
        replay(rows, word)
        end = rows[:N], walk(map(dual, word), start)[:N]
        check(rows[N:] == start[N:] and max(end[0] + end[1]) < 16, "return")
        left = observe((UNIT, UNIT), extract(word[:2]))
        right = observe(end, extract(word[:2:-1]))
        mid = tuple((i, j) for i, j in word[2] if max(i, j) < N)
        check(mid in set(moves(left, right)), word, left, right)
        check(list(pairs([left], [right])) == [(0, 0)], word)


def main(path):
    controls()
    cases = [json.loads(line) for line in Path(path).read_text().splitlines()]
    cases = [r for r in cases if "rows" in r and r["n"] == N]
    check(len(cases) == 8 and all(r["depth"] == 6 for r in cases), "catalog")
    options = list(patterns())
    left = [observe((UNIT, UNIT), p) for p in options]
    log(controls=7, patterns=len(options))
    for r in cases:
        rows = tuple(r["rows"])
        state = inputs(rows, r["witness"])
        right = [observe(state, p) for p in options]
        possible, alive = 0, 0
        sample = None
        for i, j in pairs(left, right):
            possible += 1
            middle = next(moves(left[i], right[j]), None)
            if middle is not None:
                alive += 1
                if sample is None:
                    sample = options[i], middle, options[j]
        log(rows=rows, unchanged=possible, supported=alive, example=sample)


if __name__ == "__main__":
    main(sys.argv[1])
