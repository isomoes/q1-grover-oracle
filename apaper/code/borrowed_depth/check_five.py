"""Five data wires: verify the census from 256 shapes and full truth tables.

The coverage argument and run protocol are in borrowed-depth/canonical-protocol.md.
This follow-up reads the three earlier outputs only after computing its own classes.
"""

from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import sys


LABELS = tuple(range(5))
IDENTITY = bytes(range(32))
INPUTS = (
    "f777c8a3930c9825ed9e1e18c510f5e3eff728a5d7224327958c8716324a5976",
    "11e37938c43a16333296a9d25a0d733cef782199476105bc1e2b1d9069999d98",
    "25c320a6494a479e7759317fec8ce7c08c491cbd0eacf6606db0805c98eb2eb3",
)


def check(condition, *details):
    if not condition:
        raise ValueError(details)


def report(**record):
    print(json.dumps(record, separators=(",", ":")), flush=True)


def apply(width, layers):
    """Evaluate the permutation of *all* input strings, one gate at a time."""
    outputs = bytes(range(1 << width))
    for layer in layers:
        used = set()
        for i, j in layer:
            check(0 <= i < width and 0 <= j < width and i != j, i, j)
            check(not used.intersection((i, j)), "matching", layer)
            used.update((i, j))
            outputs = bytes(x ^ (((x >> i) & 1) << j) for x in outputs)
    return outputs


def from_rows(rows):
    return bytes(
        sum(((x & row).bit_count() % 2) << i for i, row in enumerate(rows))
        for x in IDENTITY
    )


def rows_of(table):
    return [sum(((table[1 << i] >> j) & 1) << i for i in LABELS) for j in LABELS]


def extended(table):
    """Identity on the high bit, with equal data action on both branches."""
    return table + bytes(x + 32 for x in table)


def matchings(unused):
    if not unused:
        yield ()
        return
    i, rest = unused[0], unused[1:]
    yield from matchings(rest)
    for t, j in enumerate(rest):
        for sub in matchings(rest[:t] + rest[t + 1 :]):
            yield ((i, j),) + sub
            yield ((j, i),) + sub


def lookup(table):
    # translate uses 256 entries; only indices 0..31 occur.
    return table + bytes(224)


def combine(left, right):
    """Concatenate two bounded-depth catalogs; retain only minimum costs."""
    result = {}
    for table, cost in right.items():
        after = lookup(table)
        for before, base in left.items():
            out = before.translate(after)
            if base + cost < result.get(out, 99):
                result[out] = base + cost
    return result


def catalogs():
    one = {apply(5, (layer,)): layer for layer in matchings(LABELS)}
    check(len(one) == 81, "matching count")
    for a, first in one.items():
        for b, last in one.items():
            check(a.translate(lookup(b)) == apply(5, (first, last)), first, last)
    costs = {table: len(layer) for table, layer in one.items()}
    two = combine(costs, costs)
    three = combine(two, costs)
    check((len(two), len(three)) == (4211, 123781), len(two), len(three))
    four = combine(two, two)
    p47 = from_rows([1, 19, 25, 13, 3])
    check(p47 not in three and p47 in four, "zero-initialized benchmark")
    check(from_rows([22, 5, 6, 23, 24]) not in four, "separation")
    check(len(four) == 1921396 and four[IDENTITY] == 0, len(four))
    report(data_counts=[len(one), len(two), len(three), len(four)], pairs=len(two) ** 2)
    return four, [(lookup(table), cost) for table, cost in costs.items()]


def shape(code):
    """Bits from low to high: L pairing, L directions, U, V, R pairing, R directions."""

    def directed(i, j, bit):
        return (j, i) if code & (1 << bit) else (i, j)

    a, b = (4, 3) if code & 1 else (3, 4)
    c, d = (4, 2) if code & 32 else (2, 4)
    return (
        (directed(1, a, 1), directed(2, b, 2), (0, 5)),
        ((0, 2), directed(3, 4, 3), (5, 1)),
        ((3, 1), directed(2, 4, 4), (0, 5)),
        (directed(0, c, 6), directed(3, d, 7), (5, 1)),
    )


def schedule(layers, names=LABELS):
    labels = names + (5,)
    return tuple(
        tuple(sorted((labels[i], labels[j]) for i, j in layer)) for layer in layers
    )


def enumerate_gains(four):
    solutions = {}
    shapes = set()
    for code in range(256):
        layers = shape(code)
        check(schedule(layers) not in shapes, "duplicate shape", code)
        shapes.add(schedule(layers))
        l, u, v, r = (layer[:2] for layer in layers)
        data = apply(5, (l, u, ((0, 1),), v, r))
        check(apply(6, layers) == extended(data), "elimination", code)
        check(apply(6, layers[:3] + (r,)) != extended(data), "missing send", code)
        report(shape=code, rows=rows_of(data), data_four=four.get(data))
        if data in four:
            continue
        for order in (layers, layers[::-1]):
            for names in permutations(LABELS):
                instance = schedule(order, names)
                full = apply(6, instance)
                target = full[:32]
                check(max(target) < 32 and extended(target) == full, "return", code)
                check(target not in four, "lost separation", code, names)
                choices = solutions.setdefault(target, {})
                check(instance not in choices, "duplicate schedule", code, names)
                choices[instance] = code
    return solutions


def orbit(seed):
    """Close under adjacent swaps, inverse and transpose on truth tables."""
    swaps = []
    for i in range(4):
        a, b = ((i, i + 1),), ((i + 1, i),)
        swaps.append(apply(5, (a, b, a)))
    stack, seen = [seed], set()
    while stack:
        table = stack.pop()
        if table in seen:
            continue
        seen.add(table)
        check(from_rows(rows_of(table)) == table, "linearity", table)
        stack.append(bytes(table.index(i) for i in IDENTITY))
        stack.append(from_rows([table[1 << i] for i in LABELS]))
        for swap in swaps:
            stack.append(swap.translate(lookup(table)).translate(lookup(swap)))
    return seen


def classify(solutions, four, last):
    classes = []
    remaining = set(solutions)
    while remaining:
        group = orbit(min(remaining))
        check(group <= remaining, "incomplete or overlapping orbit")
        remaining -= group
        # A single matching is its own inverse. Undo just the last layer.
        costs = {
            min(four.get(m.translate(layer), 99) + extra for layer, extra in last)
            for m in group
        }
        counts = {len(solutions[m]) for m in group}
        check(len(costs) == len(counts) == 1 and max(costs) <= 9, costs, counts)
        codes = sorted({c for m in group for c in solutions[m].values()})
        count = counts.pop()
        check(len(codes) * 240 == len(group) * count, codes, count)
        classes.append((group, costs.pop(), count, codes))
    return classes


def read_results(paths):
    for name, digest in zip(paths, INPUTS, strict=True):
        data = Path(name).read_bytes()
        check(sha256(data).hexdigest() == digest, name)
        yield [json.loads(line) for line in data.splitlines()]


def compare(solutions, classes, paths):
    census, blocks, dual = read_results(paths)
    check(len(census) == 39 and len(blocks) == len(dual) == 18, "input lengths")
    check(len(solutions) == census[20]["new_maps"] == census[-1]["maps"], "maps")
    check(len(classes) == census[-1]["orbits"], "class count")
    initial = from_rows(census[21]["example"]["rows"])
    totals = {}
    for k, item in enumerate(census[22:-1], 1):
        m = from_rows(item["rows"])
        result = next(entry for entry in classes if m in entry[0])
        group, g5, count, codes = result
        classes.remove(result)
        check(item["orbit"] == k and item["size"] == len(group), k, "size")
        check((initial in group) == item["initial"], k, "initial")
        check((g5, 12) == (item["g5"], item["g4"]), k, "cost")
        check(len(item["data"]) == 5 and sum(map(len, item["data"])) == g5, k)
        check(apply(5, item["data"]) == m, k, "data schedule")
        check(schedule(item["borrowed"]) in solutions[m], k, "borrowed schedule")
        p, q = blocks[k + 1], dual[k + 1]
        check(p["rows"] == q["rows"] == item["rows"], k, "rows")
        check(p["orbit"] == q["orbit"] == k and count <= p["pairs"] == q["exact"], k)
        totals[g5] = totals.get(g5, 0) + len(group)
        report(
            orbit=k,
            maps=len(group),
            g5=g5,
            per_map=count,
            projections=p["pairs"],
            shapes=codes,
        )
    check(not classes and totals == {7: 1440, 8: 3840, 9: 1440}, totals)
    check(
        [[k, 12, totals[k]] for k in sorted(totals)] == census[-1]["g5_g4_maps"], totals
    )
    schedules = sum(map(len, solutions.values()))
    report(
        maps=len(solutions), costs=totals, schedules=schedules, shapes=schedules // 240
    )


if __name__ == "__main__":
    four, last = catalogs()
    solutions = enumerate_gains(four)
    compare(solutions, classify(solutions, four, last), sys.argv[1:])
