"""Exhaustive two-sided projection, with no bound on exterior width."""

import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from operator import itemgetter

M = (12, 31, 26, 28, 24)
I = (1, 2, 4, 8, 16)
H = (24, 1, 3, 29, 15)
FOUR = (
    ((0, 2), (3, 4), (5, 1)),
    ((2, 1), (3, 0), (4, 5)),
    ((2, 0), (4, 3), (5, 1)),
    ((0, 3), (1, 2), (4, 5)),
)
FIVE = (FOUR[0][:2], FOUR[1][:2], ((4, 1),), FOUR[2][:2], FOUR[3][:2])


def layers(sites):
    if not sites:
        yield (), ()
        return
    i, *tail = sites
    for gates, idle in layers(tail):
        yield gates, (i,) + idle
    for j in tail:
        for gates, idle in layers([k for k in tail if k != j]):
            for edge in ((i, j), (j, i)):
                yield (edge,) + gates, idle


def apply(rows, gates):
    f, h = map(list, rows)
    for i, j in gates:
        f[j] ^= f[i]
        h[i] ^= h[j]
    return tuple(f), tuple(h)


def halves(start):
    choices = list(layers(range(len(start[0]))))
    for l, u in choices:
        x = apply(start, l)
        for v, w in choices:
            base = apply(x, v)
            for r in range(min(len(u), len(w)) + 1):
                for s in combinations(u, r):
                    for t in permutations(w, r):
                        for bits in product(range(2), repeat=r):
                            paths = tuple(zip(s, t, bits))
                            y = list(map(list, base))
                            for i, j, b in paths:
                                y[b][j] ^= start[b][i]
                            yield (
                                (l, v, paths),
                                tuple(y[0] + y[1]),
                                2 * (len(l) + len(v) + r),
                            )


@lru_cache(None)
def supports(start, desc, cut):
    l, v, paths = desc
    n = len(start[0])
    x = apply(start, l)
    first = set(range(n)).difference(*l)
    last = set(range(n)).difference(*v)
    free = first - {i for i, j, b in paths}
    unused = last - {j for i, j, b in paths}
    forced = set()
    # A return mimicking a reciprocal internal update need not be forced.
    for i, j, b in paths:
        expected = [x[0][i], x[1][i]]
        expected[1 - b] ^= x[1 - b][j]
        if expected != [cut[i], cut[n + i]]:
            forced.add(i)
    out = {}
    for b in (0, 1):
        a = {x[b][i] for i in free}
        c = {x[b][j] for j in unused}
        fixed = {x[b][i if b == k else j] for i, j, k in paths}
        ext = fixed | a | c | {p ^ q for p in a for q in a | c}
        inner = set(cut[b * n : (b + 1) * n])
        out["external", b] = ext - {0}
        out["union", b] = inner | ext
        for name, indices in [
            ("spare", free),
            ("forced", first - forced),
            ("idle", first),
            ("loose", range(n)),
        ]:
            out[name, b] = (
                inner | set(x[b]) | {x[b][i] ^ q for i in indices for q in x[b]}
            )
    return out


def test_middle(left, right, starts):
    (_, a, _), (_, z, _) = left, right
    n = len(a) // 2
    changed = {i for i in range(2 * n) if a[i] != z[i]}
    if any(i in changed and i + n in changed for i in range(n)):
        return set()
    internal = set()
    for i, j in permutations(range(n), 2):
        if (
            a[i] == z[i]
            and a[n + j] == z[n + j]
            and a[j] ^ z[j] == a[i]
            and a[n + i] ^ z[n + i] == a[n + j]
        ):
            internal.update((j, n + i))
    names = {"external", "union", "spare", "forced", "idle", "loose"}
    for start, (desc, cut, _) in zip(starts, (left, right)):
        masks = supports(start, desc, cut)
        names = {
            name
            for name in names
            if all(
                a[i] ^ z[i] in masks[name, i // n]
                for i in (changed - internal if name == "external" else changed)
            )
        }
    return names


def join(p, q, n):
    # Select f whenever both components agree.
    for bits in product(range(2), repeat=n):
        key = itemgetter(*(i + b * n for i, b in enumerate(bits)))
        strict = [i for i, b in enumerate(bits) if b]
        table = defaultdict(list)
        for left in p:
            table[key(left[1])].append(left)
        for right in q:
            z = right[1]
            for left in table.get(key(z), ()):
                if all(left[1][i] != z[i] for i in strict):
                    yield left, right


def main():
    starts = ((I, I), (M, H))
    p, q = map(lambda s: list(halves(s)), starts)
    hist, passed = Counter(), Counter()
    four = []
    for left, right in join(p, q, 5):
        changes = sum(i != j for i, j in zip(left[1], right[1]))
        cost = left[2] + right[2] + changes
        hist[cost] += 1
        if not changes:
            four.append([left[0], right[0]])
        if cost < 18:
            names = sorted(test_middle(left, right, starts))
            passed.update(names)
            print(json.dumps([cost, left[0], right[0], names]))
    print(
        json.dumps(
            dict(
                target=M,
                dual=H,
                counts=[len(p), len(q)],
                histogram=hist,
                survivors={
                    k: passed[k]
                    for k in ("external", "union", "spare", "forced", "idle", "loose")
                },
                four_pairs=four,
                four=FOUR,
                five=FIVE,
            ),
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
