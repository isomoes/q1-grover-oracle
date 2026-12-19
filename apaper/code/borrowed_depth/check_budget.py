"""Deterministic column checks. Run as a module from the repository root."""

import json
import sys
from itertools import product

from .budget import budget
from .check_normalize import columns, matching
from .check_tighten import ROOT, expand, matrix
from .normalize import Result
from .tighten import tighten, worst


def gates(word):
    return sum(map(len, word))


def occupied(layer):
    return {i for gate in layer for i in gate}


def residual(n, out):
    """Read data-only matchings independently of the compression indices."""
    k = out.borrowed
    if not k:
        return
    data = [tuple(g for g in layer if max(g) < n) for layer in out.four]
    l, u, v, r = map(occupied, data)
    assert len(u & v) >= k
    assert len(l & (u | v)) >= 2 * k and len(r & (u | v)) >= 2 * k
    assert len(l | u | v | r) == n <= 2 * gates(data) - 5 * k
    for order in (out.four, out.four[::-1]):
        left, first, second, _ = order
        for w in range(n, n + k):
            (a,) = (i for g in left if w in g for i in g if i != w)
            (b,) = (i for g in first if w in g for i in g if i != w)
            (p,) = (i for g in first if a in g for i in g if i != a)
            assert max(a, b, p) < n
            assert {b, p} <= occupied(left) and p in occupied(second)


def check(n, b, word):
    g = gates(word)
    cap = max(0, (2 * g - n) // 13)
    expected = columns(word, n + b)
    assert all(c < 1 << n for c in expected[:n])
    assert expected[n:] == tuple(1 << i for i in range(n, n + b))
    old = tighten(n, b, word)
    out = budget(n, b, word)
    assert type(out) is Result and out.data == old.data and out.relays == old.relays
    assert 0 <= out.borrowed <= min(b, worst(n), cap, old.borrowed)
    assert len(out.four) == len(word) <= 4 and len(out.data) <= 5
    assert gates(out.four) <= gates(old.four) <= g
    for layers, extra in (
        (old.four, old.borrowed),
        (out.four, out.borrowed),
        (out.data, 0),
    ):
        used = matching(layers, n + extra)
        assert used - set(range(n)) == set(range(n, n + extra))
        assert gates(layers) <= g and columns(layers, n + b) == expected
    residual(n, out)
    return old, out


def control(blocks):
    check(0, 0, [])
    check(2, 1, [[(0, 1)], [(0, 2)], [(0, 2)]])
    bad = [
        (-1, 0, []),
        (1, True, []),
        (2, 0, [[]] * 5),
        (2, 0, [[(1,)]]),
        (2, 0, [[(1, 1)]]),
        (2, 0, [[(0, 1), (1, 0)]]),
        (2, 0, [[(0, 2)]]),
        (1, 1, [[(0, 1)]]),
        (1, 1, [[(1, 0)]]),
    ]
    for args in bad:
        for fn in (tighten, budget):
            try:
                fn(*args)
            except ValueError:
                continue
            raise AssertionError(args)
    sparse = expand("A", [3], 5)
    old, out = check(5, 1, sparse)
    assert gates(sparse) == 6 and old.borrowed == 1 and out.borrowed == 0
    assert gates(out.four) == 3
    widths = {}
    for n, row in blocks.items():
        _, result = check(n, row["r"], row["borrowed"])
        assert matrix(n, result.four) == tuple(row["rows"])
        widths[n] = result.borrowed
    assert widths == {5: 1, 6: 1, 8: 2, 9: 3, 12: 4, 15: 5}
    print(
        json.dumps(
            dict(
                invalid=len(bad),
                blocks=widths,
                sparse=[5, gates(sparse), old.borrowed, out.borrowed, gates(out.four)],
            )
        )
    )


def pair(types, case):
    p = [4, 5]
    q = [6, 7] if case == "cross" else [5, 4]
    word = expand(types, q, 8)
    a = [i if t == "A" else i + 2 for i, t in enumerate(types)]
    b = [i + 2 if t == "A" else i for i, t in enumerate(types)]
    if case == "unlock":
        # Moving V's second partner (4) to R lets U's first partner enter V.
        word[0].extend(zip(b, p))
        word[0].append((6, 7))
        word[3].extend([tuple(a), (5, 6)])
    else:
        word[3].extend(zip(a, q))
        if case == "side":
            word[0].append(tuple(b))
        if case == "cross":
            word[0].extend(zip(b, p))
    return word


def parallel(blocks, sizes, idle=0, pad=0):
    n = sum(sizes) + idle + pad
    word = [[], [], [], []]
    start, extra = 0, 0
    for size in sizes:
        row = blocks[size]
        labels = list(range(start, start + size)) + list(
            range(n + extra, n + extra + row["r"])
        )
        for layer, original in zip(word, row["borrowed"]):
            layer.extend((labels[i], labels[j]) for i, j in original)
        start += size
        extra += row["r"]
    for i in range(pad - 1):
        word[i].append((start + i, start + i + 1))
    return n, extra, word


def moves(blocks):
    counts = {}
    for case in ("outer", "side", "cross", "unlock"):
        counts[case] = 0
        for types, rev in product(("AA", "AB", "BA", "BB"), (False, True)):
            word = pair(types, case)
            old, out = check(8, 2, word[::-1] if rev else word)
            assert old.borrowed == 2 and not out.borrowed
            assert gates(out.four) == gates(word) - 6
            layers = out.four[::-1] if rev else out.four
            if case == "outer":
                assert {(0, 2), (1, 3)} <= set(layers[0])
            elif case == "side":
                assert {word[1][1], word[1][3]} <= set(layers[0])
            elif case == "cross":
                assert {(0, 2), (1, 3)} <= set(out.four[1])
                assert {word[2 if rev else 1][i] for i in (1, 3)} <= set(out.four[2])
            else:
                assert word[2][3] in layers[3] and word[1][1] in layers[2]
            counts[case] += 1
    widths = []
    for idle in (1, 2, 3, 64):
        old, out = check(*parallel(blocks, [9], idle=idle))
        assert old.borrowed == (2 if idle == 1 else 3)
        assert out.borrowed == max(0, 3 - idle) and gates(out.four) == 24
        widths.append([idle, old.borrowed, out.borrowed])
    print(json.dumps(dict(moves=counts, idle=widths)))


def blocks_test(blocks):
    sizes = (9, 12, 15)
    groups = [(a,) for a in sizes] + [(a, b) for a in sizes for b in sizes if a <= b]
    rows = []
    for group in groups:
        for pad in (0, 2, 3):
            n, k, word = parallel(blocks, group, pad=pad)
            _, out = check(n, k, word)
            g = gates(word)
            assert g == 8 * k + max(0, pad - 1)
            assert out.borrowed == k == (2 * g - n) // 13
            rows.append([group, pad, n, g, k])
        n, k, word = parallel(blocks, group, idle=2)
        old, out = check(n, k, word)
        assert old.borrowed == k > (2 * gates(word) - n) // 13 == k - 1
        assert out.borrowed == k - 2
    print(json.dumps(dict(equal=rows, stricter=len(groups))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    with open(ROOT + "profile/profiles.jsonl") as f:
        records = {r["n"]: r for r in map(json.loads, f) if not r["control"]}
    {"control": control, "moves": moves, "blocks": blocks_test}[sys.argv[1]](records)
