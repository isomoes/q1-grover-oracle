"""Eight-wire tests of the small-relay gate budget; see borrowed-sparse."""

import sys
from itertools import permutations, product

from profiles import witnesses
from small_width import controls, test
from width import Cut, perfect, report, require


def arrange(a, b):
    for pair in permutations(b):
        for bits in product((False, True), repeat=2):
            yield tuple(
                (v, u) if flip else (u, v)
                for u, v, flip in zip(a, pair, bits, strict=True)
            )


def one():
    for i, j in product((3, 4), (2, 5)):
        for l, r in product(arrange((1, 2), (i, 6)), arrange((0, 3), (j, 7))):
            yield l, ((0, 2), (4, 3)), ((3, 1), (2, 5)), r


def two():
    left = [l for l in perfect((2, 3, 4, 5, 6, 7)) if not any(min(e) >= 6 for e in l)]
    left.sort(key=lambda l: -sum(i in (2, 3) for i, _ in l))
    right = perfect((0, 1, 4, 5))
    right.sort(
        key=lambda r: not (set(r) == {(4, 0), (5, 1)} or any(max(e) <= 1 for e in r))
    )
    require((len(left), len(right)) == (96, 12), "outer count")
    for r, l in product(right, left):
        yield l, ((0, 4), (1, 5)), ((4, 3), (5, 2)), r


def search(k, tables):
    cut = Cut(8)
    controls(cut)
    _, data, word = next(w for w in witnesses() if w[0] == 8)
    require(test(cut, 2, 0, data, word), "positive control")
    e = tuple((i, i + k) for i in range(k))
    put = tuple((i, i + 8) for i in range(k))
    send = tuple((i + 8, i + k) for i in range(k))
    for index, (l, u, v, r) in enumerate(tables, 1):
        word = l + put, u + send, v + put, r + send
        require(sum(map(len, word)) == (12 if k == 1 else 17), "cost")
        if test(cut, k, index, (l, u, e, v, r), word):
            report(stop=index, check="inspect low and criterion")
            return
    report(exhausted=index)


if __name__ == "__main__":
    search(*{"one": (1, one()), "two": (2, two())}[sys.argv[1]])
