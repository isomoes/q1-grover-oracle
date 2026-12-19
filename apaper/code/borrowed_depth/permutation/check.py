"""Recover all depth-five permutations through six wires by column sets.

Run from the repository root as a script. No prior search or Lean data is
read. Exhaustive word simulation and the constructor use separate methods.
"""

from itertools import permutations, product
import json
from math import factorial

from schedule import synthesize


def require(condition, *details):
    if not condition:
        raise ValueError(details)


def emit(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def legal(n, word):
    for layer in word:
        ends = [w for pair in layer for w in pair]
        if len(set(ends)) != 2 * len(layer) or any(not 0 <= w < n for w in ends):
            return False
    return True


def simulate(word, value):
    for layer in word:
        for i, j in layer:
            value ^= ((value >> i) & 1) << j
    return value


def target(p, value):
    return sum(((value >> j) & 1) << i for i, j in enumerate(p))


def test_word(p, word):
    require(legal(len(p), word), p, word)
    for x in range(1 << len(p)):
        require(simulate(word, x) == target(p, x), p, word, x)


def controls():
    basic = []
    for p, depth in (((), 0), ((0, 1, 2), 0), ((1, 0), 3)):
        word = synthesize(p)
        require(len(word) == depth and word == synthesize(list(p)), p)
        test_word(p, word)
        basic.append(len(word))
    rejected = 0
    for bad in (None, "01", (0, 0), (True, 0), (-1, 0), (0, 2)):
        try:
            synthesize(bad)
        except ValueError:
            rejected += 1
            continue
        raise ValueError(("accepted invalid input", bad))
    illegal = 0
    for layer in (((0, 0),), ((0, 1), (1, 2)), ((0, 1), (0, 2)), ((1, 0), (2, 0))):
        require(not legal(3, (layer,)), layer)
        illegal += 1

    p = (1, 2, 0)
    cycle = tuple(target(p, x) for x in range(8))
    letters = tuple(permutations(range(3), 2))
    counts = []
    classes = set()
    words = inputs = 0
    for d in range(7):
        hits = 0
        for gates in product(letters, repeat=d):
            word = tuple((gate,) for gate in gates)
            outputs = tuple(simulate(word, x) for x in range(8))
            words += 1
            inputs += len(outputs)
            if outputs == cycle:
                hits += 1
                classes.add(
                    min(
                        tuple(((i + k) % 3, (j + k) % 3) for i, j in gates)
                        for k in range(3)
                    )
                )
        counts.append(hits)
    emit(
        basic=basic,
        rejected=rejected,
        illegal=illegal,
        serial_words=words,
        inputs=inputs,
    )
    require((rejected, illegal, words, inputs) == (6, 4, 55987, 447896), "controls")
    emit(three_cycle=p, serial_counts=counts, rotation_classes=len(classes))
    require(counts == [0] * 6 + [90] and len(classes) == 30, "Liu et al., Theorem 7")

    zero = (
        tuple((i, i + 3) for i in range(3)),
        tuple((i + 3, i) for i in range(3)),
        tuple((p[i] + 3, i) for i in range(3)),
        tuple((i, p[i] + 3) for i in range(3)),
    )
    require(legal(6, zero), "zero-initialized schedule")
    full = p + (3, 4, 5)
    errors = [x for x in range(64) if simulate(zero, x) != target(full, x)]
    require(errors and min(errors) >= 8, "clean versus borrowed")
    x = errors[0]
    emit(
        clean_passes=8,
        strict_failures=len(errors),
        strict_inputs=64,
        first=[x, simulate(zero, x), target(full, x)],
        word=zero,
    )


def layers(n):
    # Choose ordered sources and their paired targets; sort by source to
    # identify orders within a matching.
    for k in range(n // 2 + 1):
        for seq in permutations(range(n), 2 * k):
            if seq[:k] == tuple(sorted(seq[:k])):
                yield tuple(zip(seq[:k], seq[k:]))


def update(x, layer):
    return x ^ sum(1 << j for i, j in layer if x & (1 << i))


def depth(p):
    if all(i == j for i, j in enumerate(p)):
        return 0
    return 3 if all(p[j] == i for i, j in enumerate(p)) else 6


def search(n, expected):
    """Find every P with CX = YP; X and Y range over ordered two-layer maps."""
    basis = bytes(1 << i for i in range(n))
    moves = {}
    for layer in layers(n):
        require(legal(n, (layer,)), n, layer)
        # The action of the layer on a bit vector, stored as a byte table.
        table = bytes(update(x, layer) for x in range(256))
        require(all(simulate((layer,), x) == table[x] for x in range(1 << n)), layer)
        moves[table] = (layer,) if layer else ()
    require(len(moves) == expected, n, len(moves))
    two = {}
    for a, first in moves.items():
        left = basis.translate(a)
        for b, last in moves.items():
            cols = left.translate(b)
            if cols not in two or len(first) + len(last) < len(two[cols]):
                two[cols] = first + last
    by_set = {}
    for y in two:
        require(len(set(y)) == n, "duplicate column", y)
        by_set.setdefault(bytes(sorted(y)), []).append(y)

    shortest = {}
    joined = 0
    for table, middle in moves.items():
        for x, first in two.items():
            z = x.translate(table)
            for y in by_set.get(bytes(sorted(z)), ()):
                joined += 1
                # Z column p[i] is Y column i. Undo Y in reverse layer order.
                p = tuple(z.index(col) for col in y)
                d = len(first) + len(middle) + len(two[y])
                if p not in shortest or d < len(shortest[p]):
                    shortest[p] = first + middle + two[y][::-1]
    for p, word in shortest.items():
        test_word(p, word)

    sizes = [0] * 7
    for p in permutations(range(n)):
        if p not in shortest:
            word = synthesize(p)
            test_word(p, word)
            require(len(word) == 6, "missing short circuit", p)
        else:
            word = shortest[p]
        sizes[len(word)] += 1
        require(len(word) == depth(p), p, word)
    require(sum(sizes) == factorial(n) and sum(sizes[:6]) == len(shortest), n)
    splits = []
    for data in range(n + 1):
        histogram = [0] * 7
        for p in permutations(range(data)):
            full = p + tuple(range(data, n))
            d = len(shortest[full]) if full in shortest else 6
            require(d == depth(p), n, p, d)
            histogram[d] += 1
        require(sum(histogram) == factorial(data), n, data)
        splits.append(histogram)
    emit(
        width=n,
        layers=len(moves),
        two=len(two),
        column_sets=len(by_set),
        tested=len(moves) * len(two),
        joined=joined,
        depths=sizes,
        by_data=splits,
    )


def components(p):
    """Number of undirected components, independent of the cycle traversal."""
    names = list(range(len(p)))
    for i, j in enumerate(p):
        names = [names[i] if v == names[j] else v for v in names]
    return len(set(names))


def representatives(n, minimum=1, start=0):
    if not n:
        yield ()
    for size in range(minimum, n + 1):
        end = start + size
        cycle = tuple(range(start + 1, end)) + (start,)
        for rest in representatives(n - size, size, end):
            yield cycle + rest


def constructions(n):
    expected = factorial(n) if n <= 8 else {9: 30, 10: 42, 11: 56, 12: 77}[n]
    cases = permutations(range(n)) if n <= 8 else representatives(n)
    seen = set()
    histogram = [0] * 7
    for p in cases:
        require(p not in seen and sorted(p) == list(range(n)), n, p)
        seen.add(p)
        word = synthesize(p)
        test_word(p, word)
        require(len(word) == depth(p), p)
        require(sum(map(len, word)) == 3 * (n - components(p)), p)
        histogram[len(word)] += 1
    require(len(seen) == expected, n, len(seen))
    example = tuple(range(1, n)) + (0,) if n else ()
    require(example in seen, example)
    emit(
        data=n,
        mode="all" if n <= 8 else "partitions",
        count=len(seen),
        inputs=len(seen) << n,
        depths=histogram,
        example=example,
        word=synthesize(example),
    )


if __name__ == "__main__":
    controls()
    counts = [1, 1]
    for width in range(2, 7):
        counts.append(counts[-1] + 2 * (width - 1) * counts[-2])
    for width, expected in enumerate(counts):
        search(width, expected)
    for width in range(13):
        constructions(width)
