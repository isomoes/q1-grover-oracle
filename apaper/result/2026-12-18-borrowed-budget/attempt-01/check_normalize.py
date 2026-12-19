"""Independent column and truth-table checks; run as a module without -O."""

import json
import sys
from itertools import product

from .normalize import normalize


def log(**record):
    print(json.dumps(record, separators=(",", ":")), flush=True)


def play(layers, word):
    for layer in layers:
        for i, j in layer:
            word ^= ((word >> i) & 1) << j
    return word


def columns(layers, width):
    if width <= 12:
        return tuple(play(layers, 1 << i) for i in range(width))
    # Skip inactive controls in the large parallel examples.
    steps = [
        (sum(1 << i for i, _ in layer), {i: 1 << j for i, j in layer})
        for layer in layers
    ]
    result = []
    for i in range(width):
        word = 1 << i
        for mask, targets in steps:
            active = word & mask
            while active:
                i = active.bit_length() - 1
                word ^= targets[i]
                active ^= 1 << i
        result.append(word)
    return tuple(result)


def relay_count(n, layers):
    if len(layers) < 4:
        return 0
    odd, even = (
        set(map(tuple, x)) & set(map(tuple, y)) for x, y in zip(layers[:2], layers[2:])
    )
    return sum(
        len({j for i, j in first if i < n <= j} & {i for i, j in second if j < n <= i})
        for first, second in ((odd, even), (even, odd))
    )


def matching(layers, width):
    assert type(layers) is tuple
    used = set()
    for layer in layers:
        assert type(layer) is tuple
        seen = set()
        for gate in layer:
            assert type(gate) is tuple and len(gate) == 2
            for i in gate:
                assert type(i) is int and 0 <= i < width and i not in seen
                seen.add(i)
        used.update(seen)
    return used


def check(n, b, layers):
    width = n + b
    expected = columns(layers, width)
    valid = all(x < 1 << n for x in expected[:n]) and all(
        expected[i] == 1 << i for i in range(n, width)
    )
    try:
        result = normalize(n, b, layers)
    except ValueError:
        if valid:
            raise
        return None
    assert valid
    four, data, c, r = result
    assert r == relay_count(n, layers) <= b and 0 <= c <= min(r, n // 3)
    assert len(four) == len(layers)
    assert len(data) <= (len(layers) if len(layers) < 4 or n <= 4 else 5)
    if c:
        assert len(data) == 5 and len(data[2]) == c
    if len(layers) < 4:
        assert data == four
        for before, after in zip(layers, data):
            assert set(after) == {(i, j) for i, j in before if max(i, j) < n}
    gates = sum(map(len, layers))
    for out, extra, limit in ((four, c, gates), (data, 0, gates - 3 * r)):
        used = matching(out, n + extra)
        assert used - set(range(n)) == set(range(n, n + extra))
        assert sum(map(len, out)) <= limit and columns(out, width) == expected
        if width <= 4:
            for word in range(1 << width):
                assert play(out, word) == play(layers, word)
    return result


def controls():
    invalid = [
        (-1, 1, []),
        (1, -1, []),
        (True, 0, []),
        (0, 1.0, []),
        (2, 0, None),
        (2, 0, [None]),
        (2, 0, [[]] * 5),
        (2, 0, [[None]]),
        (2, 0, [[[0]]]),
        (2, 0, [[[0, 1, 2]]]),
        (2, 0, [[[0, True]]]),
        (2, 0, [[[0, 1.0]]]),
        (2, 0, [[[1, 1]]]),
        (2, 0, [[[-1, 0]]]),
        (2, 0, [[[1, 2]]]),
        (3, 0, [[(0, 1), (1, 2)]]),
        (1, 1, [[(0, 1)]]),
        (1, 1, [[(1, 0)]]),
    ]
    for args in invalid:
        try:
            normalize(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    assert check(0, 0, []) == ((), (), 0, 0)
    swap = check(2, 0, [[[0, 1]], [[1, 0]], [[0, 1]]])
    assert columns(swap.data, 2) == (2, 1)
    log(rejected=len(invalid), empty=True, swap=swap.data)


def matchings(wires):
    if not wires:
        yield ()
        return
    i, *rest = wires
    yield from matchings(rest)
    for j in rest:
        for tail in matchings([k for k in rest if k != j]):
            yield ((i, j),) + tail
            yield ((j, i),) + tail


def exhaustive():
    for width, size in enumerate((1, 3, 7, 25), 1):
        choices = tuple(matchings(range(width)))
        assert len(set(choices)) == len(choices) == size
        for depth in range(5):
            accepted = [0] * (width + 1)
            for layers in product(choices, repeat=depth):
                for n in range(width + 1):
                    try:
                        accepted[n] += check(n, width - n, layers) is not None
                    except Exception:
                        log(failure=layers, n=n, width=width)
                        raise
            assert accepted[-1] == size**depth
            log(
                width=width,
                depth=depth,
                tested=size**depth * (width + 1),
                accepted=sum(accepted),
                by_n=accepted,
            )


def variants(name, n, b, layers, remaining, relays):
    for rev, flip in product((False, True), repeat=2):
        trial = [
            [(j, i) if flip else (i, j) for i, j in layer]
            for layer in (layers[::-1] if rev else layers)
        ]
        try:
            matching(tuple(map(tuple, trial)), n + b)
            result = check(n, b, trial)
            if remaining is None:
                assert result is None
            else:
                assert (result.borrowed, result.relays) == (remaining, relays)
        except Exception:
            log(failure=name, reverse=rev, flip=flip, n=n, b=b, layers=trial)
            raise
        if not rev and not flip:
            example = result
    log(
        case=name,
        variants=4,
        n=n,
        b=b,
        borrowed=remaining,
        relays=relays,
        example=example if n <= 9 else None,
    )


def directed():
    def case(name, n, a, b=(), left=(), u=(), v=(), right=()):
        layers = list(map(list, (left, u, v, right)))
        for wire, (i, j) in enumerate(a + b, n):
            pair = [(i, wire), (wire, j)]
            if wire >= n + len(a):
                pair.reverse()
            for layer, gate in zip(layers, pair * 2):
                layer.append(gate)
        count = len(a + b)
        variants(name, n, count, layers, 0, count)

    e = ((0, 1),)
    case("source", 5, e, ((0, 2),))
    case("target", 5, e, ((2, 1),))
    case("duplicate", 5, e, e)
    case("chain", 5, e + ((2, 3),), ((0, 3),))
    case("vacancy", 5, e, u=((0, 2),))
    case("bridge", 6, e, ((2, 3),), u=((0, 3),), v=((2, 4), (5, 1)))
    case("two bridges", 6, e, ((2, 3),), u=((0, 3),), v=((2, 1),))
    case("common partner", 3, e, u=((0, 2),), v=((2, 1),))
    for left, right in (
        ((), (0, 3)),
        ((1, 2), ()),
        ((1, 3), (0, 3)),
        ((1, 2), (0, 2)),
        ((2, 1), (3, 0)),
        ((1, 2), (0, 3)),
        ((1, 2), (3, 0)),
    ):
        case(
            f"small {left} {right}",
            4,
            e,
            left=[left] if left else [],
            u=((0, 2),),
            v=((3, 1),),
            right=[right] if right else [],
        )
    variants("echo", 2, 1, [[(0, 2)], [(2, 1)], [(2, 1)], [(0, 2)]], 0, 0)
    variants("broken", 3, 1, [[(0, 3)], [(3, 1)], [(0, 3)], [(3, 2)]], None, None)
    nine = [
        [(5, 6), (3, 7), (4, 8), (0, 9), (1, 10), (2, 11)],
        [(0, 6), (1, 7), (2, 8), (9, 3), (10, 4), (11, 5)],
        [(6, 4), (7, 5), (8, 3), (0, 9), (1, 10), (2, 11)],
        [(6, 0), (7, 1), (8, 2), (9, 3), (10, 4), (11, 5)],
    ]
    verify_rows(nine, [96, 136, 272, 285, 115, 174, 97, 138, 276])
    variants("nine", 9, 3, nine, 3, 3)


def verify_rows(layers, rows):
    for i in range(len(rows)):
        assert play(layers, 1 << i) == sum(
            ((row >> i) & 1) << j for j, row in enumerate(rows)
        )


def census(path):
    with open(path) as source:
        records = [json.loads(line) for line in source]
    examples = [rec["example"] for rec in records if "example" in rec]
    orbits = [rec for rec in records if "orbit" in rec]
    assert len(examples) == 1 and [r["orbit"] for r in orbits] == list(range(1, 17))
    for record in examples + orbits:
        layers = record["borrowed"]
        matching(tuple(tuple(map(tuple, layer)) for layer in layers), 6)
        verify_rows(layers, record["rows"])
        for k in (1, 2, 8, 64, 256):

            def wire(i, block):
                return 5 * block + i if i < 5 else 5 * k + block

            copies = [
                [(wire(i, t), wire(j, t)) for t in range(k) for i, j in layer]
                for layer in layers
            ]
            variants(record.get("orbit", "initial"), 5 * k, k, copies, k, k)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    controls()
    exhaustive()
    census(sys.argv[1])
    directed()
    log(complete=True)
