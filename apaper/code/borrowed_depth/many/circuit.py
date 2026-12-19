"""Small CNOT realizations of simultaneous in-place binary linear maps.

This module implements the construction, not an optimizer. A missing source
is a mathematical zero; a missing destination is never accessed. All real
source and accumulator wires may have arbitrary, independent initial values.
"""

if __package__:
    from .grid import seven
else:
    from grid import seven


STRASSEN = (2, 2, seven())


def check_matrix(rows):
    m = len(rows)
    if any(type(x) is not int or not 0 <= x < 1 << m for x in rows):
        raise ValueError("expected binary square matrix as row masks")
    return m


def gray(rows, x, y, size):
    """One shear. Use each nonempty subset at the first selected physical bit."""
    real = [i for i, v in enumerate(x) if v is not None]
    for k in range(0, len(real), size):
        group = real[k : k + size]
        mask = sum(1 << j for j in group)
        fanout = {}
        for row, target in zip(rows, y, strict=True):
            if target is not None and row & mask:
                fanout.setdefault(row & mask, []).append(target)
        for pos, j in enumerate(group):
            later = group[pos + 1 :]
            length = 1 << len(later)
            subset = 1 << j
            pivot = x[j]
            for v in range(length):
                for target in fanout.get(subset, ()):
                    yield pivot, target
                if later:
                    nxt = (v + 1) % length
                    diff = v ^ (v >> 1) ^ nxt ^ (nxt >> 1)
                    bit = later[diff.bit_length() - 1]
                    yield x[bit], pivot
                    subset ^= 1 << bit


def combine(rows, p, t, x_indices):
    """The fixed matrix of a bilinear term. Pad only compile-time coefficients."""
    out = [0] * t
    for idx in x_indices:
        a, j = divmod(idx, p)
        for i, row in enumerate(rows[a * t : (a + 1) * t]):
            out[i] ^= row >> (j * t) & ((1 << t) - 1)
    return tuple(out)


def support(indices):
    # Cancel repeated occurrences of a variable in a linear form over F_2.
    present = set()
    for idx in indices:
        if idx in present:
            present.remove(idx)
        else:
            present.add(idx)
    return sorted(present)


def collect(registers, t, b, indices, send, before):
    slots = [divmod(j, b) for j in support(indices)]
    groups = []
    for k in range(0, len(registers), b):
        batch = registers[k : k + b]
        group = []
        for pos in range(t):
            leader = None
            for j, h in slots:
                i = j * t + pos
                if h >= len(batch) or i >= len(batch[h]):
                    continue
                w = batch[h][i]
                if w is None:
                    continue
                if leader is None:
                    leader = w
                else:
                    before.append((leader, w) if send else (w, leader))
            group.append(leader)
        groups.append(tuple(group))
    return tuple(groups)


def _shear(rows, xs, ys, size, formula):
    m = len(rows)
    if not m or not any(rows):
        return
    if len(xs) == 1 or formula is None or m == 1:
        for x, y in zip(xs, ys, strict=True):
            yield from gray(rows, x, y, size)
        return
    p, b, terms = formula
    t = (m + p - 1) // p
    for alpha, eta, weights, _ in terms:
        fixed = combine(rows, p, t, alpha)
        if not any(fixed):
            continue
        before = []
        u = collect(xs, t, b, eta, False, before)
        v = collect(ys, t, b, weights, True, before)
        yield from before
        yield from _shear(fixed, u, v, size, formula)
        yield from reversed(before)


def shear(rows, xs, ys, size=3, formula=STRASSEN):
    """Yield a gate sequence, assuming a preverified binary rank formula."""
    m = check_matrix(rows)
    if type(size) is not int or not 1 <= size <= 8 or not xs or len(xs) != len(ys):
        raise ValueError("group size 1..8 and equal positive copy counts required")
    wires = set()
    for registers in (xs, ys):
        for reg in registers:
            if len(reg) != m:
                raise ValueError("wrong register size")
            for w in reg:
                if w is None:
                    continue
                if type(w) is not int or w < 0 or w in wires:
                    raise ValueError("overlapping or invalid physical wire")
                wires.add(w)
    if formula is not None:
        p, b, terms = formula
        if type(p) is not int or type(b) is not int or p < 2 or b < 2:
            raise ValueError("rank formula dimensions must decrease")
        if type(terms) is not tuple or not terms:
            raise ValueError("supply a reusable tuple of verified terms")
        for a, h, w, sign in terms:
            if sign not in (-1, 1) or any(
                type(i) is not int or not 0 <= i < upper
                for ids, upper in ((a, p * p), (h, p * b), (w, p * b))
                for i in ids
            ):
                raise ValueError("invalid term")
    yield from _shear(rows, xs, ys, size, formula)


def plu(rows):
    """Return row swaps P and binary triangular factors satisfying P M = L U."""
    n = check_matrix(rows)
    upper = list(rows)
    lower = [0] * n
    swaps = []
    for i in range(n):
        pivot = next((j for j in range(i, n) if upper[j] >> i & 1), None)
        if pivot is None:
            raise ValueError("singular matrix")
        if i != pivot:
            swaps.append((i, pivot))
            for a in (upper, lower):
                a[i], a[pivot] = a[pivot], a[i]
        lower[i] |= 1 << i
        for j in range(i + 1, n):
            if upper[j] >> i & 1:
                upper[j] ^= upper[i]
                lower[j] |= 1 << i
    return swaps, tuple(lower), tuple(upper)


def triangle(rows, slots, top, size):
    n = len(rows)
    if n < 2:
        return
    left = n // 2
    right = n - left
    first = tuple(x & ((1 << left) - 1) for x in rows[:left])
    last = tuple(x >> left for x in rows[left:])
    a = tuple(s[:left] for s in slots)
    b = tuple(s[left:] for s in slots)
    padded = tuple(reg + (None,) * (right - left) for reg in a)
    if top:
        off = tuple(x >> left for x in rows[:left]) + (0,) * (right - left)
        yield from triangle(first, a, top, size)
        yield from _shear(off, b, padded, size, STRASSEN)
        yield from triangle(last, b, top, size)
    else:
        off = tuple(x & ((1 << left) - 1) for x in rows[left:])
        yield from triangle(last, b, top, size)
        yield from _shear(off, padded, b, size, STRASSEN)
        yield from triangle(first, a, top, size)


def copies(rows, r, size=3):
    """Implement r copies at the original labels. Small finite tests only."""
    n = check_matrix(rows)
    if type(r) is not int or not 1 <= r <= 16 or n > 64:
        raise ValueError("test bounds: 1..16 copies, 0..64 data wires per copy")
    if type(size) is not int or not 1 <= size <= 8:
        raise ValueError("expected group size 1..8")
    swaps, lower, upper = plu(rows)
    slots = tuple(tuple(range(j * n, (j + 1) * n)) for j in range(r))
    yield from triangle(upper, slots, True, size)
    yield from triangle(lower, slots, False, size)
    for i, j in reversed(swaps):
        for reg in slots:
            a, b = reg[i], reg[j]
            yield a, b
            yield b, a
            yield a, b
