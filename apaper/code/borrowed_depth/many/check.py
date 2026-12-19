"""Deterministic controls and bounded conformance tests for the rank compiler."""

from itertools import product
import json

from circuit import STRASSEN, copies, plu, shear
from grid import grid, layouts, recoveries, seven


if not __debug__:
    raise RuntimeError("enable assertions")


def emit(**row):
    print(json.dumps(row, sort_keys=True, separators=(",", ":")), flush=True)


def tensor(p, b, terms, modulo=0):
    """Expand products over the integers, or reduce coefficients modulo two."""
    residual = {
        (a * p + j, j * b + t, a * b + t): -1
        for a in range(p)
        for j in range(p)
        for t in range(b)
    }
    count = high = 0
    for a, h, w, sign in terms:
        count += 1
        for key in product(a, h, w):
            v = residual.get(key, 0) + sign
            if modulo:
                v %= modulo
            if v:
                residual[key] = v
            else:
                residual.pop(key, None)
        high = max(high, len(residual))
        assert high <= 500000
    if residual:
        raise ValueError(("wrong tensor", next(iter(residual.items()))))
    return count, high


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise AssertionError("accepted invalid case")


def act(wires, gates):
    # The row at each real wire is its response to all one-hot inputs.
    values = {w: 1 << w for w in wires}
    count = 0
    for i, j in gates:
        if i not in values or j not in values or i == j:
            raise ValueError(("invalid gate", i, j))
        values[j] ^= values[i]
        count += 1
        assert count <= 1000000
    return values, count


def negative():
    x, y = ((0, 1),), ((2, 3),)
    bad = 0
    for matrix in ((0,), (2,), (-1,), (True,), (2, 2)):
        bad += rejects(plu, matrix)
    bad += rejects(list, copies((1,), 0))
    bad += rejects(list, copies((1,), 1, 0))
    for target in (x, ((3, 3),), ((1,),), ((-1, 2),), ((True, 3),)):
        bad += rejects(list, shear((1, 2), x, target))
    for pair in ((1, 1), (1, 2), (-1, 1)):
        bad += rejects(act, (0, 1), (pair,))
    bad += rejects(tensor, 1, 1, ())
    bad += rejects(tensor, 1, 1, [((0,), (0,), (0,), -1)])
    bad += rejects(tensor, 2, 2, seven()[:-1], 2)
    bad += rejects(layouts, 3, 2)
    assert tensor(2, 2, seven(), 2)[0] == 7
    assert tensor(1, 1, grid(1, 0, 1))[0] == 1
    # Corrupt a sign in a nontrivial integer recovery, before mod 2.
    altered = list(grid(2, 2, 2))
    a, h, w, sign = altered[0]
    altered[0] = (a, h, w, -sign)
    bad += rejects(tensor, 8, 2, altered)
    emit(rejected=bad, seven=7, scalar=1)


def rank_checks():
    for q, d, b in ((1, 0, 1), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 4, 3)):
        p = q << d
        masks = layouts(q, d)
        assert len(set(masks)) == q * q
        assert all(x.bit_count() == d for x in masks)
        assert all(
            4 * (x & ~y).bit_count() >= d for x in masks for y in masks if x != y
        )
        arrays = list(recoveries(q, b))
        assert len(arrays) <= q * q + q * b * b
        assigned = {}
        expected = 0
        for idx, (line, calls, sign) in enumerate(arrays):
            assert len({h for h, t in calls}) == len(calls)
            for h, t in calls:
                coverage = assigned.setdefault((h, t), [0] * (q * q))
                for j in line:
                    coverage[j] += sign
            if calls:
                expected += 1 << (2 * d)
            for h, _ in calls:
                for k, _ in calls:
                    if h != k:
                        expected += 1 << (2 * d - (masks[h] & ~masks[k]).bit_count())
        assert len(assigned) == q * q * b
        for h, t in product(range(q * q), range(b)):
            assert assigned[h, t] == [int(h == k) for k in range(q * q)]
        count, high = tensor(p, b, grid(q, d, b))
        assert count == expected
        emit(
            grid=[q, d, b],
            width=p,
            products=count,
            peak_entries=high,
            arrays=len(arrays),
            recoveries=len(assigned),
            coefficients=p * p * b,
        )


def u(m, size):
    full, last = divmod(m, size)
    return full * (m + (1 << size) - 2) + (m + (1 << last) - 2 if last else 0)


def h_bound(m, r, size, formula):
    if r <= 1 or m <= 1 or formula is None:
        return r * u(m, size)
    p, b, terms = formula
    sub = h_bound((m + p - 1) // p, (r + b - 1) // b, size, formula)
    return len(terms) * (sub + 4 * m * r)


def verify_shear(rows, sources, targets, size=2, formula=STRASSEN):
    real = {
        w
        for registers in (sources, targets)
        for reg in registers
        for w in reg
        if w is not None
    }
    want = {w: 1 << w for w in real}
    for x, y in zip(sources, targets, strict=True):
        for row, target in zip(rows, y, strict=True):
            if target is not None:
                want[target] |= sum(
                    1 << s for j, s in enumerate(x) if s is not None and row >> j & 1
                )
    actual, count = act(real, shear(rows, sources, targets, size, formula))
    assert actual == want, (rows, sources, targets, actual, want)
    assert count <= h_bound(len(rows), len(sources), size, formula)
    return count


def coordinates(m, r, mask, side):
    # Holes in the mathematical register and gaps in physical wire labels.
    return tuple(
        tuple(
            2 * i + side if mask >> i & 1 else None for i in range(k * m, (k + 1) * m)
        )
        for k in range(r)
    )


def shears():
    for n in range(1, 4):
        source = (tuple(range(n)),)
        target = (tuple(range(n, 2 * n)),)
        maximal = []
        for size in range(1, n + 1):
            peak = 0
            for m in product(range(1 << n), repeat=n):
                count = verify_shear(m, source, target, size, None)
                peak = max(peak, count)
            assert peak == u(n, size)
            maximal.append(peak)
        emit(gray=n, cases=n * (1 << (n * n)), maxima=maximal)
    counts = []
    for rows in product(range(4), repeat=2):
        for a, b in product(range(16), repeat=2):
            counts.append(
                verify_shear(rows, coordinates(2, 2, a, 0), coordinates(2, 2, b, 1), 1)
            )
    assert len(counts) == 4096 and max(counts) <= 27
    emit(masked=len(counts), maximum=max(counts), total=sum(counts), bound=27)
    cases = total = peak = 0
    for m, r in product(range(1, 10), range(1, 8)):
        goal = tuple(((i + 5) * 93 ^ (1 << i) ^ (r * 11)) % (1 << m) for i in range(m))
        all_bits = (1 << (m * r)) - 1
        even = sum(1 << i for i in range(0, m * r, 2))
        drop = sum(1 << i for i in range(m * r) if (3 * i + i // m) % 5)
        for a, b in (
            (all_bits, all_bits),
            (even, all_bits ^ even),
            (drop, even),
            (all_bits >> m, drop),
        ):
            count = verify_shear(goal, coordinates(m, r, a, 0), coordinates(m, r, b, 1))
            cases += 1
            peak = max(peak, count)
            total += count
    emit(irregular=cases, maximum=peak, total=total)
    rank = (8, 2, tuple(grid(2, 2, 2)))
    for m, r in ((8, 2), (9, 3)):
        rows = tuple(((i + 1) * 79) % (1 << m) for i in range(m))
        x = coordinates(m, r, (1 << (m * r)) - 1, 0)
        y = coordinates(m, r, (1 << (m * r)) - 1 - int(r == 3) * 5, 1)
        count = verify_shear(rows, x, y, 2, rank)
        emit(
            grid_circuit=[m, r],
            products=len(rank[2]),
            gates=count,
            bound=h_bound(m, r, 2, rank),
        )


def linear(rows, x):
    return sum(((row & x).bit_count() % 2) << i for i, row in enumerate(rows))


def cost_bound(n, r, s):
    # Two independent triangular trees. Charge even absent/zero submatrices.
    if n <= 1:
        return 0
    a, b = n // 2, n - n // 2
    return cost_bound(a, r, s) + cost_bound(b, r, s) + 2 * h_bound(b, r, s, STRASSEN)


def test_map(rows, r, size, full_inputs=False):
    n = len(rows)
    swaps, lower, upper = plu(rows)
    for i in range(n):
        assert lower[i] >> i == 1 and upper[i] & ((2 << i) - 1) == 1 << i
    for x in range(1 << n) if full_inputs else (1 << j for j in range(n)):
        permuted = linear(rows, x)
        for i, j in swaps:
            if ((permuted >> i) ^ (permuted >> j)) & 1:
                permuted ^= (1 << i) | (1 << j)
        assert permuted == linear(lower, linear(upper, x))
    actual, gates = act(range(r * n), copies(rows, r, size))
    assert all(
        actual[k * n + i] == row << (k * n)
        for k in range(r)
        for i, row in enumerate(rows)
    )
    if full_inputs:
        for x in range(1 << n):
            v = x
            for c, t in copies(rows, r, size):
                v ^= (v >> c & 1) << t
            assert v == linear(rows, x)
    assert gates <= cost_bound(n, r, size) + 3 * r * len(swaps)
    return gates, len(swaps)


def large(n):
    # Invertible by construction. Start in reverse physical order.
    rows = [1 << (n - 1 - i) for i in range(n)]
    for k in range(4 * n):
        i = (k + k // n) % n
        j = (i + 1 + (7 * k + k // n) % (n - 1)) % n
        rows[j] ^= rows[i]
    return tuple(rows)


def matrices():
    for n in range(4):
        cases = total = high = pivoted = inputs = 0
        for rows in product(range(1 << n), repeat=n):
            if len({linear(rows, x) for x in range(1 << n)}) != 1 << n:
                continue
            cases += 1
            for r in range(1, 6):
                count, k = test_map(rows, r, 2, r == 1)
                high = max(high, count)
                total += count
                if r == 1:
                    inputs += 1 << n
                    pivoted += bool(k)
        assert cases == (1, 1, 6, 168)[n]
        emit(
            small=n,
            maps=cases,
            instances=5 * cases,
            pivoted=pivoted,
            inputs=inputs,
            columns=15 * n * cases,
            gates=total,
            maximum=high,
        )
    for n in (4, 5, 8, 9, 16, 17, 32, 33, 64):
        rows = large(n)
        rs = (1, 2, 3, 5, 8, 9)
        results = [test_map(rows, r, 3) for r in rs]
        emit(
            n=n,
            copies=rs,
            swaps=results[0][1],
            columns=sum(rs) * n,
            counts=[g for g, _ in results],
            bounds=[cost_bound(n, r, 3) + 3 * r * results[0][1] for r in rs],
        )


if __name__ == "__main__":
    negative()
    rank_checks()
    shears()
    matrices()
    emit(completed=True)
