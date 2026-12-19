"""Independent truth-table and column checks for the small-width boundary."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


def report(**data):
    print(json.dumps(data, separators=(",", ":")), flush=True)


def layers(n):
    for k in range(n // 2 + 1):
        for p in permutations(range(n), 2 * k):
            if tuple(sorted(p[::2])) == p[::2]:
                yield tuple(zip(p[::2], p[1::2]))


def apply(x, gates):
    return x ^ sum(1 << j for i, j in gates if x & (1 << i))


def transposed(cols):
    return tuple(
        sum(1 << j for j, v in enumerate(cols) if v & (1 << i))
        for i in range(len(cols))
    )


def permutation(columns):
    out = [0]
    for col in columns:
        out += [v ^ col for v in out]
    return tuple(out)


def columns(p):
    return tuple(p[i] for i in range(1, len(p)) if i & (i - 1) == 0)


def invert(p):
    return tuple(p.index(i) for i in range(len(p)))


def symmetries(matrix):
    n = len(matrix)
    table = permutation(transposed(matrix))
    for p in (table, invert(table)):
        for q in (p, permutation(transposed(columns(p)))):
            for order in permutations(range(n)):
                rename = permutation([1 << i for i in order])
                yield tuple(rename[q[i]] for i in invert(rename))


def invertible(n, span=(0,)):
    if len(span) == 1 << n:
        yield span
    else:
        for col in range(1, 1 << n):
            if col not in span:
                yield from invertible(n, span + tuple(v ^ col for v in span))


def diameters(records):
    for n in range(1, 5):
        header, *hard = [r for r in records if r["n"] == n]
        identity = tuple(range(1 << n))
        one = {tuple(apply(x, g) for x in identity) for g in layers(n)}

        def combine(front, back):
            return {tuple(b[i] for i in a) for a in front for b in back}

        two = combine(one, one)
        three = combine(two, one)
        four = combine(two, two)
        five = combine(two, three)
        group = set(invertible(n))
        all_six = combine(five, one)
        check(all_six == group and len(group) == header["size"], n, "coverage")
        counts = list(map(len, ({identity}, one, two, three, four, five, group)))
        check(
            [b - a for a, b in zip([0] + counts, counts) if b != a]
            == header["new_maps"],
            n,
        )
        uncovered = group - five
        for case in hard:
            images = set(symmetries(case["rows"]))
            check(len(images) == case["size"] and images <= uncovered, case)
            uncovered -= images
        check(not uncovered, n)
        report(n=n, reachable=counts, residual=len(group - five), orbits=len(hard))
        if n == 4:
            check(
                (1, 4, 8, 2)
                in {transposed(columns(p)) for p in symmetries(hard[0]["rows"])},
                "three-cycle",
            )
            return four, five


D = range(4)
MATCH = tuple(layers(4))


def free(gates):
    return tuple(i for i in D if all(i != a and i != b for a, b in gates))


def variants(outer, inner):
    for k in range(min(len(outer), len(inner)) + 1):
        for starts in combinations(outer, k):
            for ends in permutations(inner, k):
                for directions in product((0, 1), repeat=k):
                    first, second = [], []
                    for a, (x, y, d) in enumerate(zip(starts, ends, directions), 4):
                        first.append((a, x) if d else (x, a))
                        second.append((y, a) if d else (a, y))
                    yield tuple(first), tuple(second), set(starts), set(ends)


def extend(cols, gates, count):
    images = [apply(x, gates) for x in cols]
    return tuple(
        sum(1 << j for j, x in enumerate(images) if x & (1 << i))
        for i in range(4 + count)
    )


def cuts(table):
    forward = columns(table)
    dual = transposed(columns(invert(table)))
    for outer, inner in product(MATCH, repeat=2):
        free1, free2 = free(outer), free(inner)
        for first, second, starts, ends in variants(free1, free2):
            rows = []
            pools = [[], [], [], []]
            for t, cols in enumerate((forward, dual)):
                gates = outer + first
                next_gates = inner + second
                if t:
                    gates = tuple((b, a) for a, b in gates)
                    next_gates = tuple((b, a) for a, b in next_gates)
                half = tuple(apply(x, gates) for x in cols)
                at_one = transposed(tuple(v & 15 for v in half))
                at_two = extend(half, next_gates, len(first))
                rows.append(at_two[:4])
                for loosen in range(4):
                    outside = [0] + [
                        at_one[i] for i in free1 if loosen & 1 or i not in starts
                    ]
                    partners = [at_one[i] for i in free2 if loosen & 2 or i not in ends]
                    values = set(at_two[4:])
                    for x in outside:
                        values.update(x ^ y for y in outside + partners)
                    pools[loosen].append(values)
            yield rows, pools


def compare(left, right):
    """Index primal or dual agreement separately at each site, then intersect."""
    index = [[[0] * 16 for _ in D] for _ in range(2)]
    for k, (board, _) in enumerate(right):
        for t, i in product((0, 1), D):
            index[t][i][board[t][i]] |= 1 << k
    for a in left:
        hits = -1
        for i in D:
            hits &= index[0][i][a[0][0][i]] | index[1][i][a[0][1][i]]
        while hits:
            bit = hits & -hits
            yield a, right[bit.bit_length() - 1]
            hits ^= bit


def test(first, second):
    (f, h), left = first
    (g, k), right = second
    diff = ([x ^ y for x, y in zip(f, g)], [x ^ y for x, y in zip(h, k)])
    edges = []
    together = 0
    for i, j in permutations(D, 2):
        if (
            diff[0][i] == 0
            and diff[1][j] == 0
            and diff[0][j] == f[i]
            and diff[1][i] == h[j]
        ):
            mask = (1 << i) | (1 << j)
            edges.append(mask)
            together |= mask
    covers = [0] + edges
    if any(x & y == 0 for x, y in combinations(edges, 2)):
        covers.append(15)
    simple, strict = [], []
    for a, b in zip(left, right):
        missing = 0
        for t, i in product((0, 1), D):
            d = diff[t][i]
            if d and d not in a[t] & b[t]:
                missing |= 1 << i
        simple.append(missing & ~together == 0)
        strict.append(any(missing & ~cover == 0 for cover in covers))
    return simple, strict


def controls(left, four, five):
    m = min(five - four)
    positive = list(cuts(m))
    check(any(test(a, b)[1][0] for a, b in compare(left, positive)), "data-only")
    relay = (((0, 4), (2, 3)), ((4, 1), (0, 2)), ((0, 4),), ((4, 1), (2, 3)), ((1, 2),))
    table = tuple(range(32))
    for layer in relay:
        table = tuple(apply(x, layer) for x in table)
    check(
        max(table[:16]) < 16 and table[16:] == tuple(x | 16 for x in table[:16]),
        "relay",
    )
    first = (((2, 3),), ((0, 2),), ((0, 4),), ((4, 1),))
    second = (((1, 2),), ((2, 3),), (), ())
    locations = [
        (l, u, p, q)
        for l, u in product(MATCH, repeat=2)
        for p, q, _, _ in variants(free(l), free(u))
    ]
    a = left[locations.index(first)]
    b = list(cuts(table[:16]))[locations.index(second)]
    check(test(a, b)[1][0] and len(list(compare([a], [b]))) == 1, "crossing")
    report(
        positive_rows=transposed(columns(m)),
        relay=transposed(columns(table[:16])),
        patterns=len(left),
    )


def main(records, prior):
    four, five = diameters(records)
    left = list(cuts(tuple(range(16))))
    check(len(left) == prior[0]["patterns"], "local count")
    controls(left, four, five)
    for case in prior[1:]:
        m = permutation(transposed(case["rows"]))
        right = list(cuts(m))
        local, joint = [0] * 4, [0] * 4
        matches = 0
        for a, b in compare(left, right):
            matches += 1
            simple, strict = test(a, b)
            for i in range(4):
                local[i] += simple[i]
                joint[i] += strict[i]
        report(rows=case["rows"], unchanged=matches, local=local, joint=joint)
        check(matches == case["unchanged"] and joint[0] == case["supported"], case)


if __name__ == "__main__":
    main(
        *(
            [json.loads(s) for s in Path(p).read_text().splitlines()]
            for p in sys.argv[1:]
        )
    )
