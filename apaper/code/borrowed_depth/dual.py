"""Independent verification of the five-wire block constraints by duality.

Fix the two outer matchings. At every middle wire compare the pair of
primal and dual row masks that can arrive from the two sides.
"""

from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
import sys


I = (1, 2, 4, 8, 16)
N = len(I)
CENSUS = "f777c8a3930c9825ed9e1e18c510f5e3eff728a5d7224327958c8716324a5976"
BLOCKS = "11e37938c43a16333296a9d25a0d733cef782199476105bc1e2b1d9069999d98"


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def load(filename, digest):
    with open(filename, "rb") as f:
        raw = f.read()
    require(sha256(raw).hexdigest() == digest, "hash", filename)
    return list(map(json.loads, raw.splitlines()))


def dual(m):
    # h_i is orthogonal to rows j != i and has inner product 1 with row i.
    return tuple(
        next(
            x
            for x in range(32)
            if all((x & r).bit_count() % 2 == (j == i) for j, r in enumerate(m))
        )
        for i in range(N)
    )


def layers():
    edges = [(i, j) for i in range(N) for j in range(N) if i != j]
    for size in range(3):
        for layer in combinations(edges, size):
            if len({k for g in layer for k in g}) == 2 * size:
                yield layer


def step(start, layer):
    rows = list(start)
    for i, j in layer:
        rows[j] ^= start[i]
    return tuple(rows)


def domains(start, outer):
    """A positive option adds to the primal, a negative one to the dual.

    Absolute codes 1..5 refer to internal partners, 6..10 to outside paths.
    Code 0 covers all interactions without a projected effect.
    """
    f = step(start, outer)
    h = step(dual(start), tuple((j, i) for i, j in outer))
    require(dual(h) == f, "duality", start, outer)
    used = {i for gate in outer for i in gate}
    rows = []
    for j in range(N):
        options = {(f[j], h[j]): [0]}
        for i in range(N):
            for source in range(2):
                if (source == 0 and i == j) or (source == 1 and i in used):
                    continue
                code = 1 + i + N * source
                options.setdefault((f[j] ^ f[i], h[j]), []).append(code)
                options.setdefault((f[j], h[j] ^ h[i]), []).append(-code)
        rows.append(options)
    return rows


def meet(p, q):
    return [(x, y) for label, a in p.items() if label in q for x in a for y in q[label]]


def supported(dom, j, side, code):
    if not 0 < abs(code) <= N:
        return True
    other = abs(code) - 1
    opposite = -(j + 1) if code > 0 else j + 1
    return any(pair[side] == opposite for pair in dom[other])


def prune(dom):
    while True:
        new = [
            [
                pair
                for pair in choices
                if all(supported(dom, j, s, c) for s, c in enumerate(pair))
            ]
            for j, choices in enumerate(dom)
        ]
        if not all(new) or dom == new:
            return new
        dom = new


def options(dom, assigned=()):
    """Fix both inner actions at a site and propagate the partner constraints."""
    j = len(assigned)
    if j == N:
        # Reaching the end implies every forced internal partner was present.
        yield tuple(zip(*assigned, strict=True))
        return
    for pair in dom[j]:
        new = dom.copy()
        new[j] = [pair]
        if len(dom[j]) > 1:
            new = prune(new)
        if all(new):
            yield from options(new, assigned + (pair,))


def distinct(actions):
    paths = [abs(c) for c in actions if abs(c) > N]
    return len(set(paths)) == len(paths)


def forced(outer, actions):
    return (
        len(outer) == 2
        and 0 not in actions
        and sum(abs(c) > N for c in actions) == 1
        and all(abs(c) != N + i + 1 for i, c in enumerate(actions))
    )


def witness_side(first, second):
    outer = tuple(sorted((i, j) for i, j in first if i < N and j < N))
    labels = [0] * N
    for i, j in second:
        if i < N and j < N:
            labels[i], labels[j] = -j - 1, i + 1
        elif i == N:
            labels[j] = next((a + 1 + N for a, b in first if b == N), 0)
        else:
            labels[i] = next((-b - 1 - N for a, b in first if a == N), 0)
    return outer, tuple(labels)


def verify(m, expected, witness):
    matchings = list(layers())
    require(len(matchings) == 81, "matching count")
    front = {l: domains(I, l) for l in matchings}
    back = {r: domains(m, r) for r in matchings}
    at_cut = after_pruning = internal = count = bad_p = bad_q = 0
    raw_pairs = 0
    seen = False
    for l, left in front.items():
        for r, right in back.items():
            dom = [meet(a, b) for a, b in zip(left, right, strict=True)]
            if not all(dom):
                continue
            at_cut += 1
            raw_pairs += prod(map(len, dom))
            dom = prune(dom)
            if not all(dom):
                continue
            after_pruning += 1
            for u, v in options(dom):
                internal += 1
                if not distinct(u) or not distinct(v):
                    continue
                count += 1
                bad_p += not forced(l, u)
                bad_q += not forced(r, v)
                if ((l, u), (r, v)) == witness:
                    seen = True
    require(seen, "missing witness", m)
    require(
        (count, bad_p, bad_q)
        == (expected["pairs"], expected["bad_P"], expected["bad_Q"]),
        "wrong totals",
        m,
        count,
        bad_p,
        bad_q,
    )
    print(
        json.dumps(
            dict(
                orbit=expected.get("orbit", "identity"),
                rows=m,
                dual=dual(m),
                outer=at_cut,
                choices=raw_pairs,
                pruned_outer=after_pruning,
                internal=internal,
                exact=count,
                bad_P=bad_p,
                bad_Q=bad_q,
            ),
            separators=(",", ":"),
        ),
        flush=True,
    )


if __name__ == "__main__":
    records = load(sys.argv[1], CENSUS)
    reference = load(sys.argv[2], BLOCKS)
    samples = [r["example"] for r in records if "example" in r]
    samples += [r for r in records if "orbit" in r]
    idle = witness_side([], [])
    verify(I, reference[0]["identity"], (idle, idle))
    for sample, expected in zip(samples, reference[1:], strict=True):
        require(sample["rows"] == expected["rows"], "targets")
        l, u, v, r = sample["borrowed"]
        verify(
            tuple(sample["rows"]), expected, (witness_side(l, u), witness_side(r, v))
        )
