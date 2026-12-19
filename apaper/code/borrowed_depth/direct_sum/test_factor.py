"""Deterministic controls and a complete matching census."""

import hashlib
import json
import sys
from collections import Counter
from dataclasses import asdict, replace
from itertools import product

from check import apply, check
from factor import factor


def emit(**fields):
    print(json.dumps(fields, sort_keys=True), flush=True)


def test(n, table, full=False):
    try:
        result = factor(n, table)
        metrics = check(n, table, result, full)
        return result, metrics
    except Exception:
        print("failing input:", n, table, file=sys.stderr)
        raise


def controls():
    shift = (((0, 2), (1, 3)), ((2, 1), (0, 4)), ((0, 2), (1, 3)), ((2, 1), (0, 3)))
    rigid = (
        ((1, 2), (3, 4), (0, 5)),
        ((0, 3), (2, 4), (5, 1)),
        ((2, 1), (4, 3), (0, 5)),
        ((3, 0), (2, 4), (5, 1)),
    )
    mixed = tuple(
        left + tuple((s + 5, t + 5) for s, t in right)
        for left, right in zip(shift, rigid)
    )
    cases = [
        ("empty", 0, []),
        ("idle", 3, []),
        ("connected", 3, [[[0, 1]], [[1, 2]]]),
        ("common", 2, [[], [(0, 1)], [(0, 1)]]),
        ("unused", 2, [[(0, 1)], [], [], [(0, 1)]]),
        ("shift", 5, shift),
        ("reverse", 5, shift[::-1]),
        ("rigid", 6, rigid),
        ("mixed", 11, mixed),
        (
            "permuted",
            11,
            [[(s * 7 % 11, t * 7 % 11) for s, t in layer] for layer in mixed],
        ),
    ]
    for name, n, table in cases:
        res, counts = test(n, table, True)
        rows = [
            sum(((apply(table, 1 << j) >> i) & 1) << j for j in range(n))
            for i in range(n)
        ]
        if name in ("shift", "reverse"):
            assert rows == [1, 3, 4, 12, 17] and counts["shifts"] == 1
            assert (0, 1) in res.layers[2 if name == "shift" else 1]
        if name == "rigid":
            assert rows == [22, 5, 6, 23, 24, 32] and res.borrowed == ((5,),)
        if name in ("mixed", "permuted"):
            assert counts["shifts"] == counts["assigned"] == 1
        emit(case=name, n=n, table=table, rows=rows, result=asdict(res), counts=counts)
    invalid = [
        (-1, []),
        (True, []),
        (2.0, []),
        (2, None),
        (2, [[]] * 5),
        (2, [None]),
        (2, [[None]]),
        (2, [[(0,)]]),
        (2, [[(0, 0)]]),
        (2, [[(-1, 1)]]),
        (2, [[(0, 2)]]),
        (2, [[(False, 1)]]),
        (2, [[(0, "1")]]),
        (3, [[(0, 1), (1, 2)]]),
    ]
    for n, table in invalid:
        try:
            factor(n, table)
        except ValueError:
            continue
        raise AssertionError((n, table))
    good = factor(5, shift)
    for bad in (
        replace(
            good,
            layers=tuple(
                tuple(g for g in layer if g != (0, 1)) for layer in good.layers
            ),
        ),
        replace(good, layers=(((0, 1), (0, 1)),) + good.layers[1:]),
        replace(good, crossing=0),
        replace(good, returns=()),
    ):
        try:
            check(5, shift, bad)
        except AssertionError:
            continue
        raise AssertionError(bad)
    emit(rejected_inputs=invalid, rejected_mutations=4)


def matchings(wires):
    if not wires:
        yield ()
        return
    x, *rest = wires
    yield from matchings(rest)
    for y in rest:
        for tail in matchings([z for z in rest if z != y]):
            yield ((x, y),) + tail
            yield ((y, x),) + tail


def census():
    for n, size in enumerate((1, 1, 3, 7, 25)):
        choices = list(matchings(range(n)))
        assert len(choices) == len({frozenset(m) for m in choices}) == size
        totals = Counter()
        inputs, outputs = hashlib.sha256(), hashlib.sha256()
        for table in product(choices, repeat=4):
            res, counts = test(n, table)
            inputs.update((repr(table) + "\n").encode())
            outputs.update((repr(res) + "\n").encode())
            totals.update(counts)
            totals["tables"] += 1
            for key in ("assigned", "r", "c", "shifts", "p", "u"):
                totals["with_" + key] += int(counts[key] > 0)
        assert totals["tables"] == size**4
        emit(
            n=n,
            layers=size,
            counts=totals,
            inputs=inputs.hexdigest(),
            outputs=outputs.hexdigest(),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    {"controls": controls, "census": census}[sys.argv[1]]()
