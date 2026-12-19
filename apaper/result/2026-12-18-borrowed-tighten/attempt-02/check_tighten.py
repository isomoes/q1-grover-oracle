"""Run as a module from the repository root, without -O."""

import json
import sys
from collections import Counter
from itertools import product

from .check_normalize import columns, matching
from .normalize import Result, normalize
from .tighten import tighten, worst

ROOT = "apaper/result/2026-12-18-borrowed-"


def matrix(n, layers):
    return tuple(
        sum(((col >> i) & 1) << j for j, col in enumerate(columns(layers, n)))
        for i in range(n)
    )


def check(n, b, layers):
    width = n + b
    expected = columns(layers, width)
    assert all(c < 1 << n for c in expected[:n])
    assert all(expected[i] == 1 << i for i in range(n, width))
    old = normalize(n, b, layers)
    out = tighten(n, b, layers)
    assert type(out) is Result and out.data == old.data and out.relays == old.relays
    assert 0 <= out.borrowed <= min(b, worst(n), old.borrowed)
    if old.borrowed <= worst(n):
        assert out == old
    assert len(out.four) == len(layers) <= 4 and len(out.data) <= 5
    if len(out.data) == 5:
        assert len(out.data[2]) == old.borrowed <= n // 3
    for word, extra in ((out.four, out.borrowed), (out.data, 0)):
        used = matching(word, n + extra)
        assert used - set(range(n)) == set(range(n, n + extra))
        assert sum(map(len, word)) <= sum(map(len, layers))
        assert columns(word, width) == expected
    return out


def control():
    assert [worst(i) for i in range(16)] == [
        0,
        0,
        0,
        0,
        0,
        1,
        1,
        1,
        2,
        3,
        2,
        3,
        4,
        3,
        4,
        5,
    ]
    check(0, 0, [])
    assert check(2, 0, [[(0, 1)]]).four == (((0, 1),),)
    check(1, 2, [[(1, 2)], [(1, 2)]])
    check(3, 1, [[(0, 3)], [(3, 1)], [(0, 3)], [(3, 1)]])
    invalid = [
        (-1, 0, []),
        (0, True, []),
        (2, 0, [[]] * 5),
        (2, 0, [[(0, 0)]]),
        (2, 0, [[(0, 2)]]),
        (2, 0, [[(0, 1), (1, 0)]]),
        (2, 0, [[(1,)]]),
        (1, 1, [[(0, 1)]]),
        (1, 1, [[(1, 0)]]),
    ]
    for args in invalid:
        for fn in (normalize, tighten):
            try:
                fn(*args)
            except ValueError:
                continue
            raise AssertionError(args)
    blocks = {}
    with open(ROOT + "profile/profiles.jsonl") as f:
        for record in map(json.loads, f):
            if record["control"]:
                continue
            n, b = record["n"], record["r"]
            out = check(n, b, record["borrowed"])
            assert matrix(n, out.four) == tuple(record["rows"])
            assert out.borrowed == b == worst(n)
            blocks[n] = b
    assert blocks == {5: 1, 6: 1, 8: 2, 9: 3, 12: 4, 15: 5}
    print(json.dumps(dict(valid=4, invalid=len(invalid), blocks=blocks)))


def partial(wires):
    if not wires:
        yield ()
        return
    a, *rest = wires
    yield from partial(rest)
    for b in rest:
        for tail in partial([i for i in rest if i != b]):
            for gate in ((a, b), (b, a)):
                yield (gate,) + tail


def expand(types, partners, start):
    """Return four layers before adding the two outer matchings."""
    layers = [[], [], [], []]
    r = len(types)
    for x, (kind, q) in enumerate(zip(types, partners)):
        y, p, w = x + r, x + 2 * r, start + x
        put, send = (x, w), (w, y)
        order = layers if kind == "A" else layers[::-1]
        for layer, gate in zip(order, (put, send, put, send)):
            layer.append(gate)
        layers[1].append((x, p) if kind == "A" else (p, y))
        layers[2].append((q, y) if kind == "A" else (x, q))
    return layers


def six():
    certs, actual, widths = Counter(), Counter(), Counter()
    with open(ROOT + "width/six-resynthesis.jsonl") as f:
        for row in map(json.loads, f):
            if "circuit" in row:
                word = row["circuit"]
                matching(tuple(tuple(map(tuple, l)) for l in word), 6)
                m = matrix(6, word)
                assert len(word) == 4 and m == tuple(row["rows"])
                certs[m] += 1
    for types, q in product(("AA", "AB", "BA", "BB"), ((4, 5), (5, 4))):
        l, u, v, r = expand(types, q, 6)
        left, right = (
            list(partial([i for i in range(6) if all(i not in g for g in layer)]))
            for layer in (l, r)
        )
        assert len(left) == len(right) == 25
        for first, last in product(left, right):
            out = check(6, 2, [l + list(first), u, v, r + list(last)])
            full = len(first) == len(last) == 2
            assert len(out.data[2]) == 2 and out.borrowed == int(not full)
            widths[out.borrowed] += 1
            if full and types == "AA" and q == (5, 4):
                actual[matrix(6, out.four)] += 1
    assert actual == certs and sum(actual.values()) == 144
    assert widths == {0: 1152, 1: 3848}
    print(json.dumps(dict(widths=widths, certificates=sum(certs.values()))))


def residue():
    counts = Counter()
    for r in range(2, 65):
        spare = 3 * r
        n = spare + 1
        assert worst(n) == r - 1
        for kind, rev, case in product(
            "AB", (False, True), ("outer", "side", "cross", "idle")
        ):
            p = list(range(2 * r, spare))
            q = p.copy()
            if case == "cross":
                q[0] = spare
            layers = expand(kind * r, q, n + 2)
            for i in range(r):
                a, b = (i, i + r) if kind == "A" else (i + r, i)
                if i or case != "outer":
                    layers[0].append((b, spare if not i and case == "side" else p[i]))
                layers[3].append((a, q[i]))
            out = check(n, r + 2, layers[::-1] if rev else layers)
            assert out.borrowed == r - 1 and len(out.data[2]) == r
            word = out.four[::-1] if rev else out.four
            if case == "idle":
                assert all(any(spare in g for g in layer) for layer in word)
                assert sum(map(len, word)) == sum(map(len, layers))
            else:
                assert sum(map(len, word)) == sum(map(len, layers)) - 3
                if case == "outer":
                    assert (0, r) in word[0]
                elif case == "side":
                    assert (0, r) in word[1] and layers[1][1] in word[0]
                else:
                    assert (0, r) in out.four[1] and layers[2 if rev else 1][
                        1
                    ] in out.four[2]
            counts[case] += 1
        types = ("AB" * r)[:r]
        layers = expand(types, p[::-1], n + 1)
        for i, kind in enumerate(types):
            a, b = (i, i + r) if kind == "A" else (i + r, i)
            layers[0].append((b, p[i]))
            layers[3].append((a, p[i]))
        out = check(n, r + 1, layers)
        assert out.borrowed == r - 1 and all(
            any(spare in g for g in l) for l in out.four
        )
        counts["mixed"] += 1
    print(json.dumps(dict(r=[2, 64], cases=counts)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    {"control": control, "six": six, "residue": residue}[sys.argv[1]]()
