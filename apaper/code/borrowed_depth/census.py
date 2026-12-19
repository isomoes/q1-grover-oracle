"""Exact short-depth census. Independent of the single-relay search and rules.

Linear maps are tuples of *columns*: the images of the unit input vectors.
Each witness is stored as (gate count, tuple of directed matching indices).
"""

from itertools import permutations
import json
from math import factorial


def report(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def unit(n):
    return tuple(1 << i for i in range(n))


def matchings(n):
    """Each directed matching has a unique ordering by increasing control."""
    result = []
    for k in range(n // 2 + 1):
        before = len(result)
        for ends in permutations(range(n), 2 * k):
            controls = ends[::2]
            if tuple(sorted(controls)) == controls:
                result.append(tuple(zip(controls, ends[1::2], strict=True)))
        count = factorial(n) // (factorial(n - 2 * k) * factorial(k))
        require(len(result) - before == count, "layer count", n, k)
    return result


def matching_table(n, layer):
    # Simultaneous action on a bit string. No output is used as another input.
    return tuple(x ^ sum(((x >> i) & 1) << j for i, j in layer) for x in range(1 << n))


def images(columns, x):
    y = 0
    for i, c in enumerate(columns):
        if (x >> i) & 1:
            y ^= c
    return y


def transpose(columns):
    return tuple(
        sum(((c >> j) & 1) << i for i, c in enumerate(columns))
        for j in range(len(columns))
    )


def inverse(columns):
    table = {images(columns, x): x for x in range(1 << len(columns))}
    require(len(table) == 1 << len(columns), "singular", columns)
    return tuple(table[c] for c in unit(len(columns)))


def pack(columns):
    # Exact dense key for columns that each fit in n bits.
    n = len(columns)
    value = 0
    for c in columns:
        value = (value << n) | c
    return value


def update(book, columns, candidate):
    old = book.get(columns)
    if old is None or candidate < old:
        book[columns] = candidate


class Catalog:
    def __init__(self, width):
        self.width = width
        self.layers = matchings(width)
        self.lookup = [matching_table(width, layer) for layer in self.layers]
        self.two = self.append(self.append({unit(width): (0, ())}))

    def append(self, book):
        result = {}
        for i, table in enumerate(self.lookup):
            weight = len(self.layers[i])
            for cols, (cost, word) in book.items():
                new = tuple(table[c] for c in cols)
                update(result, new, (cost + weight, word + (i,)))
        return result

    def undo_pair(self, word):
        a, b = (self.lookup[i] for i in word)
        return tuple(a[v] for v in b)

    def decode(self, word):
        return tuple(self.layers[i] for i in word)


def data_balls(catalog):
    """Forward dynamic program; no promise about the placement of a CNOT."""
    n = catalog.width
    three = catalog.append(catalog.two)
    four = bytearray(1 << (n * n))
    for table in catalog.lookup:
        for cols in three:
            four[pack(tuple(table[c] for c in cols))] = 1
    counts = [len(catalog.layers), len(catalog.two), len(three), four.count(1)]
    if n == 2:
        require((2, 1) not in catalog.two and (2, 1) in three, "SWAP")
    if n == 5:
        p47 = transpose((1, 19, 25, 13, 3))
        require(counts[:3] == [81, 4211, 123781], "P47 counts", counts)
        require(p47 not in three and four[pack(p47)], "P47 data depth")
    report(n=n, data_reachable=counts)
    return three, four


def buckets(n, full):
    """A and B can meet with strict return iff these signatures agree."""
    result = {}
    for cols, (cost, word) in full.two.items():
        inv = full.undo_pair(word)
        require(tuple(inv[c] for c in cols) == unit(full.width), "inverse", word)
        rows = transpose(tuple(inv[c] for c in unit(full.width)))
        key = (cols[n:], rows[n:])
        result.setdefault(key, []).append((cols[:n], cost, word, inv))
    return result


def strict_gains(data, four, full):
    n = data.width
    groups = buckets(n, full)
    # Check the identity block using the actual enumeration before skipping
    # its self-product, which is exactly the previously computed data ball.
    tail = unit(full.width)[n:]
    idle = groups.pop((tail, tail))
    require(
        {cols: cost for cols, cost, _, _ in idle}
        == {cols: cost for cols, (cost, _) in data.two.items()},
        "identity bucket",
        n,
        full.width,
    )
    extra = {}
    pairs = 0
    for group in groups.values():
        pairs += len(group) ** 2
        for _, cost_b, word_b, inv in group:
            for a, cost_a, word_a, _ in group:
                m = tuple(inv[c] for c in a)
                require(max(m) < 1 << n, "return", n, m)
                if not four[pack(m)]:
                    update(extra, m, (cost_a + cost_b, word_a + word_b[::-1]))
    report(
        n=n,
        b=full.width - n,
        full_layers=len(full.layers),
        full_two=len(full.two),
        signatures=len(groups) + 1,
        identity_pairs=len(idle) ** 2,
        other_pairs=pairs,
        new_maps=len(extra),
    )
    return extra


def data_five(m, data, three):
    best = None
    for cost, word in data.two.values():
        inv = data.undo_pair(word)
        previous = three.get(tuple(inv[c] for c in m))
        if previous is not None:
            # inv already undid the suffix. Replay the suffix itself forward.
            candidate = (previous[0] + cost, previous[1] + word)
            if best is None or candidate < best:
                best = candidate
    require(best is not None, "no data five", m)
    return best[0], data.decode(best[1])


def suffix_control(data):
    # Exercise the reconstruction before the full census. The last two
    # layers of the first failed witness did not commute.
    m = transpose((22, 5, 6, 23, 24))
    cost, circuit = data_five(m, data, data.append(data.two))
    replay(m, data.width, cost, circuit)
    require(circuit[-2:] != circuit[-2:][::-1], "suffix control")
    bad = circuit[:-2] + circuit[-2:][::-1]
    try:
        replay(m, data.width, cost, bad)
    except ValueError as exc:
        require(exc.args[0][0] == "incorrect circuit", "unexpected failure", exc)
    else:
        raise ValueError("suffix reversal was not detected")
    report(control="restored chronological suffix", count=cost, swapped_rejected=True)


def replay(m, width, cost, circuit):
    """Gate-by-gate on each input, including every borrowed assignment."""
    n = len(m)
    require(sum(map(len, circuit)) == cost, "gate count", cost, circuit)
    for layer in circuit:
        ends = {i for gate in layer for i in gate}
        require(
            len(ends) == 2 * len(layer) and ends <= set(range(width)),
            "illegal layer",
            layer,
        )
    for x in range(1 << width):
        bits = [bool(x & (1 << k)) for k in range(width)]
        for layer in circuit:
            for i, j in layer:
                if bits[i]:
                    bits[j] = not bits[j]
        y = sum(int(value) << k for k, value in enumerate(bits))
        want = images(m, x) | ((x >> n) << n)
        require(y == want, "incorrect circuit", x, y, want, circuit)


def orbit(m):
    """Only for final reporting. No permutation is free in the search."""
    n = len(m)
    rev = inverse(m)
    result = set()
    for order in permutations(range(n)):
        renumber = tuple(
            sum(((v >> i) & 1) << k for k, i in enumerate(order)) for v in range(1 << n)
        )
        for cols in (m, rev, transpose(m), transpose(rev)):
            result.add(tuple(renumber[cols[i]] for i in order))
    return result


def witness(m, data, three, full, gains):
    g4, word = gains[m]
    anc = full.decode(word)
    g5, bare = data_five(m, data, three)
    require(g4 >= g5 + 3 and len(anc) == 4 and len(bare) == 5, "tradeoff", m)
    replay(m, full.width, g4, anc)
    replay(m, data.width, g5, bare)
    return dict(rows=transpose(m), g5=g5, g4=g4, data=bare, borrowed=anc)


def classify(data, three, full, gains):
    known = transpose((22, 5, 6, 23, 24))
    require(known in gains, "initial witness missing")
    report(example=witness(known, data, three, full, gains))
    remaining = set(gains)
    number = 0
    costs = {}
    for m in sorted(gains):
        if m not in remaining:
            continue
        family = orbit(m)
        require(m in family and family <= remaining, "incomplete orbit", m)
        remaining.difference_update(family)
        require({gains[a][0] for a in family} == {gains[m][0]}, "symmetry cost", m)
        number += 1
        sample = witness(m, data, three, full, gains)
        key = (sample["g5"], sample["g4"])
        costs[key] = costs.get(key, 0) + len(family)
        report(orbit=number, size=len(family), initial=known in family, **sample)
    require(not remaining, "unclassified")
    report(
        orbits=number,
        maps=len(gains),
        g5_g4_maps=[[*pair, count] for pair, count in sorted(costs.items())],
    )


if __name__ == "__main__":
    catalogs = {w: Catalog(w) for w in range(1, 7)}
    suffix_control(catalogs[5])
    for n in range(1, 6):
        data = catalogs[n]
        three, four = data_balls(data)
        for w in range(n + 1, 7):
            full = catalogs[w]
            gains = strict_gains(data, four, full)
            if n < 5:
                require(not gains, "smaller separation", n, w, next(iter(gains), None))
            else:
                classify(data, three, full, gains)
