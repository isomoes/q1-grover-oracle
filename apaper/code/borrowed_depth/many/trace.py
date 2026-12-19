"""Test the trace encoding, borrowed-wire action, and the order of cut matrices."""

from itertools import permutations, product
from math import factorial
import json


if not __debug__:
    raise RuntimeError("enable assertions")


def emit(**row):
    print(json.dumps(row, separators=(",", ":"), sort_keys=True), flush=True)


def encode(n, cap, word):
    assert len(word) <= cap
    recent, layers = [0] * n, []
    for i, j in word:
        z = max(recent[i], recent[j])
        if z == len(layers):
            layers.append([])
        layers[z].append((i, j))
        recent[i] = recent[j] = z + 1
    eligible = list(range(n))
    bits = records = 0
    offset = 0
    base = 1
    for layer in layers:
        order = {}
        used = []
        for i, j in layer:
            label = min(u for u in (i, j) if u in eligible)
            assert label not in order
            order[label] = 2 * (j if label == i else i) + int(label == j)
            used.extend((i, j))
        assert len(set(used)) == len(used)
        for a in eligible:
            if a in order:
                bits |= 1 << offset
                records += order[a] * base
                base *= 2 * n
            offset += 1
        eligible = sorted(used)
    assert offset + len(eligible) == n + 2 * len(word)
    # The terminator and both fixed-length paddings are all zeros.
    return bits + (records << (n + 2 * cap))


def decode(n, cap, code):
    base = 1 << (n + 2 * cap)
    assert 0 <= code < base * (2 * n) ** cap
    records, bits = divmod(code, base)
    eligible = list(range(n))
    word = []
    while True:
        bits, mask = divmod(bits, 1 << len(eligible))
        if not mask:
            assert not bits and not records
            return tuple(word)
        used = set()
        for pos, mark in enumerate(eligible):
            if mask >> pos & 1:
                records, token = divmod(records, 2 * n)
                partner, reverse = divmod(token, 2)
                assert partner != mark and partner not in used and mark not in used
                used.update((partner, mark))
                word.append((partner, mark) if reverse else (mark, partner))
                assert len(word) <= cap
        eligible = sorted(used)


def local(n, word):
    # Ordered per-wire observations invariant under disjoint adjacent swaps.
    out = [[] for _ in range(n)]
    for i, j in word:
        out[i].append(2 * j)
        out[j].append(2 * i + 1)
    return out


def propagate(info, m):
    fixed = list(range(m))
    known = set(fixed)
    for i in fixed:
        for entry in info[i]:
            j = entry // 2
            if j not in known:
                known.add(j)
                fixed.append(j)
    return len(fixed) == len(info)


def components(n, word, m):
    groups = [{i} for i in range(n)]
    for i, j in word:
        if groups[i] != groups[j]:
            joined = groups[i] | groups[j]
            for k in joined:
                groups[k] = joined
    return all(min(groups[j]) < m for j in range(m, n))


def matrices(n, word):
    rows = [1 << j for j in range(n)]
    for i, j in word:
        rows[j] ^= rows[i]
    return tuple(rows)


def cut(n, m, word):
    forward = matrices(n, word)
    inverse = matrices(n, reversed(word))
    return tuple(x >> m for x in forward), inverse[m:]


def strict(n, m, rows):
    return rows[m:] == tuple(1 << j for j in range(m, n)) and all(
        x < 1 << m for x in rows[:m]
    )


def controls():
    a, b, c = (1, 2), (0, 1), (2, 0)
    assert cut(3, 2, (a,)) == cut(3, 2, (b, a))
    assert cut(3, 2, (a,)) != cut(3, 2, (a, b))
    assert strict(3, 2, matrices(3, (a, a, b)))
    z = cut(3, 2, ())
    assert cut(3, 2, (a,))[0] == z[0] and cut(3, 2, (a,))[1] != z[1]
    assert cut(3, 2, (c,))[1] == z[1] and cut(3, 2, (c,))[0] != z[0]
    assert not strict(3, 2, matrices(3, (a,))) and not strict(3, 2, matrices(3, (c,)))
    # Two isolated borrowed labels can be exchanged without changing the trace.
    assert not propagate(local(4, (b,)), 2)
    assert encode(4, 3, (b, (2, 3))) == encode(4, 3, ((2, 3), b))
    assert encode(4, 3, (a, b)) != encode(4, 3, (b, a))
    for n in range(2, 6):
        assert decode(n, 7, encode(n, 7, ())) == ()
    emit(
        controls=[
            "cut_order",
            "column_only",
            "row_only",
            "idle",
            "disjoint",
            "intersecting",
            "empty",
        ]
    )


def conform(n, cap):
    gates = tuple(permutations(range(n), 2))
    counts = []
    for length in range(cap + 1):
        seen = set()
        words = fixed_tests = cut_tests = 0
        free, returned = [0] * n, [0] * n
        for w in product(gates, repeat=length):
            words += 1
            code = encode(n, cap, w)
            rep = decode(n, cap, code)
            records = local(n, w)
            assert local(n, rep) == records
            if code in seen:
                continue
            seen.add(code)
            assert len(seen) <= 250000
            action = matrices(n, w)
            assert action == matrices(n, rep)
            for m in range(1, n + 1):
                b = n - m
                covered = components(n, w, m)
                assert covered == propagate(records, m)
                if covered:
                    free[b] += 1
                    if n <= 4:
                        for tail in permutations(range(m, n)):
                            pi = tuple(range(m)) + tail
                            moved = tuple((pi[i], pi[j]) for i, j in rep)
                            assert (local(n, moved) == records) == (
                                pi == tuple(range(n))
                            )
                            fixed_tests += 1
                if strict(n, m, action):
                    returned[b] += 1
                    if b:
                        for i in range(len(rep) + 1):
                            assert cut(n, m, rep[:i]) == cut(n, m, rep[i:][::-1])
                            cut_tests += 1
                elif n <= 3:
                    # Conversely, accepting a cut would imply a strict return.
                    i = length // 2
                    assert cut(n, m, rep[:i]) != cut(n, m, rep[i:][::-1])
                    cut_tests += 1
        expected = (
            1
            if not length
            else sum(
                (-1) ** (j + 1)
                * factorial(n)
                // (factorial(n - 2 * j) * factorial(j))
                * counts[-j]
                for j in range(1, min(n // 2, length) + 1)
            )
        )
        assert words == (n * (n - 1)) ** length
        assert len(seen) == expected == free[0] == returned[0]
        counts.append(expected)
        assert sum(counts) <= (1 << n) * (8 * n) ** length
        assert all(count % factorial(b) == 0 for b, count in enumerate(free))
        emit(
            n=n,
            length=length,
            words=words,
            traces=expected,
            free=free,
            stabilizers=fixed_tests,
            strict=returned,
            cuts=cut_tests,
        )


if __name__ == "__main__":
    controls()
    for n, cap in ((2, 7), (3, 6), (4, 5), (5, 4)):
        conform(n, cap)
    emit(completed=True)
