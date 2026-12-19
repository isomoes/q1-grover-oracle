"""Independent finite check of the nine-wire instance. Read one JSON record."""

import json
import sys


def require(ok):
    if not ok:
        raise ValueError("control failed")


def simulate(layers, rows, width, sizes):
    require(list(map(len, layers)) == sizes)
    for gates in layers:
        used = [j for edge in gates for j in edge]
        require(len(set(used)) == len(used) == 2 * len(gates))
        require(all(0 <= j < width for j in used))
    for x in range(1 << width):
        y = x
        for gates in layers:
            for c, t in gates:
                y ^= ((y >> c) & 1) << t
        target = sum(((x & m).bit_count() % 2) << j for j, m in enumerate(rows))
        require(y == target | ((x >> len(rows)) << len(rows)))
    print("truth table", width, 1 << width, sizes, "OK")


def matchings(vertices, allowed=None):
    if not vertices:
        yield ()
        return
    i, *rest = vertices
    yield from matchings(rest, allowed)
    for k, j in enumerate(rest):
        for edge in ((i, j), (j, i)):
            if allowed is None or edge in allowed:
                for tail in matchings(rest[:k] + rest[k + 1 :], allowed):
                    yield (edge,) + tail


def advance(base, gates):
    # F rows and G columns, expressed in the input frame of the block.
    f, h = map(list, base)
    for c, t in gates:
        f[t] ^= f[c]
        h[c] ^= h[t]
    return tuple(f), tuple(h)


def outer_filter(left, right, j):
    """R bitsets. If either coordinate agrees, make no further demand.
    Otherwise both layers must act, on opposite coordinates."""
    equal = [{}, {}]
    change = [{}, {}]
    for k, b in enumerate(right):
        bit = 1 << k
        for s in range(2):
            v = b[s][j]
            equal[s][v] = equal[s].get(v, 0) | bit
            # R keeps coordinate s and changes 1-s by one basis vector.
            for z in b[1 - s]:
                key = v, b[1 - s][j] ^ z
                change[s][key] = change[s].get(key, 0) | bit
    for k, a in enumerate(left):
        mask = 0
        for s in range(2):
            v = a[s][j]
            mask |= equal[s].get(v, 0)
            for z in a[s]:
                mask |= change[s].get((v ^ z, a[1 - s][j]), 0)
        yield k, mask


def inner(base, other):
    # For each internal edge both its endpoints are now fixed. Test if
    # the opposite side could correct each discrepancy with one addition.
    n = len(base[0])

    def possible(j, f, h):
        x = f ^ other[0][j]
        y = h ^ other[1][j]
        return (not x and (not y or y in other[1])) or (not y and x in other[0])

    f, h = base
    edges = {
        (c, t)
        for c in range(n)
        for t in range(n)
        if c != t and possible(c, f[c], h[c] ^ h[t]) and possible(t, f[t] ^ f[c], h[t])
    }
    for gates in matchings(range(n), edges):
        yield gates, advance(base, gates), free(n, gates)


def free(n, gates):
    return set(range(n)).difference(i for e in gates for i in e)


def routes(initial, outer, inner_free, j):
    yield None, 0, 0
    if j in inner_free:
        for i in sorted(free(len(initial[0]), outer)):
            yield (i, j, "+"), initial[0][i], 0
            yield (i, j, "-"), 0, initial[1][i]


def solve(residuals, j, p, q):
    if j == len(residuals):
        yield p, q
        return
    for a, b in residuals[j]:
        if a and any(z[0] == a[0] for z in p):
            continue
        if b and any(z[0] == b[0] for z in q):
            continue
        yield from solve(
            residuals, j + 1, p + ([a] if a else []), q + ([b] if b else [])
        )


def audit(rows):
    n = len(rows)
    unit = tuple(1 << i for i in range(n))
    # Column i of inverse M is the unique preimage of e_i.
    images = [
        sum(((m & x).bit_count() & 1) << j for j, m in enumerate(rows))
        for x in range(1 << n)
    ]
    start = unit, unit
    end = rows, tuple(images.index(e) for e in unit)
    layers = list(matchings(range(n)))
    size = len(layers)
    require(size == len(set(layers)) == {1: 1, 9: 26785}[n])
    left = [advance(start, g) for g in layers]
    right = [advance(end, g) for g in layers]
    masks = [(1 << size) - 1] * size
    print("outer", n, size, size**2)
    for j in range(n):
        for k, mask in outer_filter(left, right, j):
            masks[k] &= mask
        print("after wire", j, sum(m.bit_count() for m in masks))
    tested = 0
    found = []
    for k, mask in enumerate(masks):
        while mask:
            t = (mask & -mask).bit_length() - 1
            mask &= mask - 1
            l, r = layers[k], layers[t]
            a, b = left[k], right[t]
            us, vs = list(inner(a, b)), list(inner(b, a))
            for u, x, iu in us:
                for v, y, iv in vs:
                    tested += 1
                    residuals = []
                    for j in range(n):
                        df, dh = x[0][j] ^ y[0][j], x[1][j] ^ y[1][j]
                        choices = [
                            (p, q)
                            for p, f, h in routes(start, l, iu, j)
                            for q, g, w in routes(end, r, iv, j)
                            if f ^ g == df and h ^ w == dh
                        ]
                        if not choices:
                            break
                        residuals.append(choices)
                    else:
                        for p, q in solve(residuals, 0, [], []):
                            print("solution L U V R P Q", l, u, v, r, p, q)
                            found.append(((l, u, v, r), p, q))
    print("internal quadruples", tested, "solutions", len(found))
    return found


if __name__ == "__main__":
    record = json.load(sys.stdin)
    target = tuple(record["rows"])
    require(target == (96, 136, 272, 285, 115, 174, 97, 138, 276))
    small = audit((1,))
    require(len(small) == 3 and all(p == q for _, p, q in small))
    simulate(record["data"], target, 9, [3] * 5)
    simulate(record["borrowed"], target, 12, [6] * 4)
    answers = audit(target)
    bad = sum(
        not (
            all(len(g) == 3 for g in gates)
            and [z[2] for z in p] == ["+"] * 3
            and [z[2] for z in q] == ["-"] * 3
        )
        for gates, p, q in answers
    )
    print("exceptions", bad, "criterion", bool(answers) and bad == 0)
