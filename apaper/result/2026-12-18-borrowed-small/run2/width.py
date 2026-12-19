"""Look for a block that attains the four-layer borrowed width bound.

Search only the proposed cyclic family for upper bounds. For a lower
bound the block may lie inside a circuit of any width, with any invertible
linear action outside. Compare primal and dual rows at the middle cut.
"""

from itertools import product
import json
from math import factorial


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def report(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def matchings(wires):
    if not wires:
        yield ()
        return
    a, *rest = wires
    yield from matchings(rest)
    for i, b in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1 :]):
            yield ((a, b),) + tail
            yield ((b, a),) + tail


def perfect(wires):
    return sorted(
        tuple(sorted(m)) for m in matchings(wires) if 2 * len(m) == len(wires)
    )


def unit(n):
    return tuple(1 << i for i in range(n))


def act(rows, layer):
    result = list(rows)
    used = set()
    for i, j in layer:
        require(0 <= i < len(rows) and 0 <= j < len(rows), "wire")
        used.update((i, j))
        result[j] ^= rows[i]
    require(len(used) == 2 * len(layer), "matching", layer)
    return tuple(result)


def apply(n, circuit):
    rows = unit(n)
    for layer in circuit:
        rows = act(rows, layer)
    return rows


def dual(n, circuit):
    out = apply(n, (tuple((j, i) for i, j in layer) for layer in circuit))
    for i, u in enumerate(apply(n, circuit)):
        for j, v in enumerate(out):
            require((u & v).bit_count() % 2 == (i == j), "pairing", i, j)
    return out


def replay(m, r, word):
    n = len(m)
    for x in range(1 << (n + r)):
        y = x
        for layer in word:
            for i, j in layer:
                y ^= ((y >> i) & 1) << j
        want = (x >> n) << n
        for i, row in enumerate(m):
            want |= ((row & x).bit_count() & 1) << i
        require(y == want, "basis replay", x, y, want)


def labels(f, h, layer):
    """A signed partner code: internal ±(i+1), return ±(n+i+1), or 0.

    Positive codes update the primal. Negative ones update the dual.
    A zero represents all interactions invisible to both projections.
    """
    n = len(f)
    a = act(f, layer)
    b = act(h, tuple((j, i) for i, j in layer))
    used = {j for gate in layer for j in gate}
    for j in range(n):
        at = {(a[j], b[j]): [0]}
        for i in range(n):
            if i != j:
                at.setdefault((a[j] ^ a[i], b[j]), []).append(i + 1)
                at.setdefault((a[j], b[j] ^ b[i]), []).append(-i - 1)
            if i not in used:
                at.setdefault((a[j] ^ f[i], b[j]), []).append(n + i + 1)
                at.setdefault((a[j], b[j] ^ h[i]), []).append(-n - i - 1)
        yield at


def assignments(domains, partial=()):
    """Enforce both ends of each internal gate and distinct path starts."""
    n = len(domains)
    j = len(partial)
    if j == n:
        yield tuple(zip(*partial, strict=True))
        return
    for pair in domains[j]:
        rest = domains.copy()
        rest[j] = (pair,)
        for side, code in enumerate(pair):
            if not code:
                continue
            k = abs(code) - 1
            if k >= n:
                if any(abs(p[side]) == abs(code) for p in partial):
                    break
            else:
                opposite = -j - 1 if code > 0 else j + 1
                rest[k] = tuple(p for p in rest[k] if p[side] == opposite)
                if not rest[k]:
                    break
        else:
            yield from assignments(rest, partial + (pair,))


def actual(first, second, n):
    """Project the concrete witness onto the same signed partner codes."""
    inner = tuple(sorted((i, j) for i, j in first if i < n and j < n))
    actions = [0] * n
    for i, j in second:
        if i < n and j < n:
            actions[i], actions[j] = -j - 1, i + 1
        elif i >= n and j < n:
            actions[j] = next((n + a + 1 for a, b in first if b == i and a < n), 0)
        elif j >= n and i < n:
            actions[i] = next((-n - b - 1 for a, b in first if a == j and b < n), 0)
    return inner, tuple(actions)


class Cut:
    def __init__(self, n):
        self.n = n
        self.layers = sorted(tuple(sorted(m)) for m in matchings(range(n)))
        count = sum(
            factorial(n) // (factorial(n - 2 * k) * factorial(k))
            for k in range(n // 2 + 1)
        )
        require(len(set(self.layers)) == len(self.layers) == count, "layers", n)
        # Map (site, pair of masks) to the set of left outer matchings.
        # Thus intersection tests *every* left/right pair, without visiting
        # all pairs that already miss one another at a single site.
        self.lookup = [{} for _ in range(n)]
        for index, l in enumerate(self.layers):
            bit = 1 << index
            for j, table in enumerate(labels(unit(n), unit(n), l)):
                where = self.lookup[j]
                for key in table:
                    where[key] = where.get(key, 0) | bit

    def meet(self, m, h):
        for r in self.layers:
            back = []
            possible = (1 << len(self.layers)) - 1
            for j, table in enumerate(labels(m, h, r)):
                where = self.lookup[j]
                found = 0
                for key in table:
                    found |= where.get(key, 0)
                possible &= found
                if not possible:
                    break
                back.append(table)
            while possible:
                low = possible & -possible
                possible -= low
                l = self.layers[low.bit_length() - 1]
                front = labels(unit(self.n), unit(self.n), l)
                choices = [
                    tuple(p for t in a if t in b for p in product(a[t], b[t]))
                    for a, b in zip(front, back, strict=True)
                ]
                for u, v in assignments(choices):
                    yield (l, u), (r, v)

    def check(self, r, data, borrowed):
        n = self.n
        m = apply(n, data)
        require(apply(n + r, borrowed) == m + unit(n + r)[n:], "upper bound")
        h = dual(n, data)
        witness = actual(*borrowed[:2], n), actual(*borrowed[:1:-1], n)
        (first, u), (last, v) = witness
        # Check the concrete witness even if enumeration stops at an early
        # counterexample to the sufficient condition.
        domains = []
        for a, b, x, y in zip(
            labels(unit(n), unit(n), first), labels(m, h, last), u, v, strict=True
        ):
            require(any(x in a[t] and y in b.get(t, ()) for t in a), "witness", m)
            domains.append(((x, y),))
        require(list(assignments(domains)) == [(u, v)], "witness partners")
        count = 0
        seen = False
        full = True
        for pair in self.meet(m, h):
            count += 1
            seen |= pair == witness
            (l, x), (last, y) = pair
            if 2 * len(l) + r != n or sum(c > n for c in x) != r:
                return dict(
                    rows=m,
                    forced=False,
                    full=False,
                    complete=False,
                    pairs_checked=count,
                    counterexample=pair,
                )
            full &= (
                2 * len(last) + r == n
                and sum(c < -n for c in y) == r
                and 0 not in x
                and 0 not in y
            )
        require(seen, "witness skipped", m)
        replay(m, 0, data)
        replay(m, r, borrowed)
        return dict(
            rows=m,
            dual=h,
            forced=True,
            full=full,
            complete=True,
            pairs_checked=count,
            data=data,
            borrowed=borrowed,
            witness=witness,
        )


def cycle(r, first, last):
    u = tuple((i, 2 * r + i) for i in range(r))
    v = tuple((2 * r + i, r + (i + 1) % r) for i in range(r))
    a = tuple((i, r + i) for i in range(r))
    put = tuple((i, 3 * r + i) for i in range(r))
    send = tuple((3 * r + i, r + i) for i in range(r))
    return (first, u, a, v, last), (first + put, u + send, v + put, last + send)


def controls():
    cut = Cut(5)
    data = (
        ((1, 2), (3, 4)),
        ((0, 3), (2, 4)),
        ((0, 1),),
        ((2, 1), (4, 3)),
        ((3, 0), (2, 4)),
    )
    anc = (
        data[0] + ((0, 5),),
        data[1] + ((5, 1),),
        data[3] + ((0, 5),),
        data[4] + ((5, 1),),
    )
    positive = cut.check(1, data, anc)
    negative = cut.check(1, ((),) * 5, ((),) * 4)
    require(positive["full"] and positive["pairs_checked"] == 1, "five-wire control")
    require(
        not negative["forced"] and negative["counterexample"] == (((), (0,) * 5),) * 2,
        "identity control",
    )
    report(controls="passed", positive=positive["rows"], negative=negative["rows"])


if __name__ == "__main__":
    controls()
    cut = Cut(6)
    left = perfect((2, 3, 4, 5))
    right = perfect((0, 1, 4, 5))
    require(len(left) == len(right) == 12, "family size")
    for i, (l, last) in enumerate(product(left, right), 1):
        result = cut.check(2, *cycle(2, l, last))
        report(index=i, L=l, R=last, **result)
        if result["forced"]:
            break
