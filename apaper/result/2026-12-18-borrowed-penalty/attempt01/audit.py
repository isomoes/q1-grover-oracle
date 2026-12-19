"""Read-only independent replay. Run with python3 -B in an attempt directory."""

import json
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
S = range(5)
TARGET = (12, 31, 26, 28, 24)
UNIT = (1, 2, 4, 8, 16)


def generate(a, b):
    if not a:
        yield ()
        return
    i, *tail = a
    yield from generate(tail, b)
    for j in b:
        for rest in generate(tail, b - {j}):
            yield ((i, j, 0),) + rest
            yield ((i, j, 1),) + rest


def descriptions():
    layers = []
    for size in range(3):
        for edges in combinations(permutations(S, 2), size):
            busy = set().union(*edges)
            if len(busy) == 2 * size:
                layers.append((edges, set(S) - busy))
    assert len(layers) == 81
    for l, a in layers:
        for u, b in layers:
            for paths in generate(sorted(a), b):
                yield l, u, paths


def simulate(initial, desc):
    # Pack the two components into disjoint bit fields on each physical wire.
    l, u, paths = desc
    state = list(initial) + [0] * len(paths)
    first, second = list(l), list(u)
    for w, (i, j, direction) in enumerate(paths, 5):
        first.append((w, i) if direction else (i, w))
        second.append((j, w) if direction else (w, j))
    for g in (first, second):
        for a, b in g:
            state[b] ^= state[a] & 31
            state[a] ^= state[b] & 992
        if g is first:
            x = state[:5]
    return tuple(state[:5]), x, state[5:]


def value(row, bit):
    return (row >> (5 * bit)) & 31


def masks(initial, desc, bit):
    y, x, ext = simulate(initial, desc)
    l, u, paths = desc
    a = set(S).difference(*l)
    b = set(S).difference(*u)
    fixed = set()
    for i, j, side in paths:
        if y[i] ^ x[i] != (x[j] & (31 if side else 992)):
            fixed.add(i)
    free = a - {i for i, j, s in paths}
    unused = b - {j for i, j, s in paths}
    res = {value(row, bit) for row in ext}
    for i in free | {None}:
        for j in free | unused | {None}:
            res.add(value((0 if i is None else x[i]) ^ (0 if j is None else x[j]), bit))
    inner = {value(row, bit) for row in y}
    out = {"external": res, "union": res | inner}
    for name, pool in zip(
        ("loose", "idle", "forced", "spare"), (S, a, a - fixed, free)
    ):
        out[name] = inner | {
            value(t ^ r, bit) for t in x for r in [0] + [x[i] for i in pool]
        }
    return out


def verify_pair(starts, descs, p, q):
    d = [a ^ b for a, b in zip(p, q)]
    allowed = {"external", "union", "spare", "forced", "idle", "loose"}
    for i, diff in enumerate(d):
        if not diff:
            continue
        side = int(diff > 31)
        assert not (diff & 31 and diff & 992)
        partner = any(
            i != j
            and (p[j] & (992 if side else 31)) == diff
            and d[j] == (p[i] & (31 if side else 992))
            for j in S
        )
        for start, desc in zip(starts, descs):
            for name, pool in masks(start, desc, side).items():
                if name == "external" and partner:
                    continue
                if value(diff, side) not in pool:
                    allowed.discard(name)
    return tuple(sorted(allowed))


def normalize(desc):
    return tuple(tuple(sorted(map(tuple, items))) for items in desc)


def verify_schedule(gates, width, total):
    assert len(gates) == 10 - width and sum(map(len, gates)) == total
    rows = [1 << i for i in range(width)]
    for layer in gates:
        wires = [i for edge in layer for i in edge]
        assert len(set(wires)) == len(wires) and set(wires) <= set(range(width))
        for i, j in layer:
            rows[j] ^= rows[i]
    assert rows == list(TARGET) + ([32] if width == 6 else [])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for step in ("controls", "enumerate_pairs"):
        assert (ROOT / (step + ".exit")).read_text() == "0\n"
        assert not (ROOT / (step + ".stderr")).read_bytes()
    control = json.loads((ROOT / "controls.jsonl").read_text())
    assert control["one_visible"] and control["exterior_gate"]
    records = list(
        map(json.loads, (ROOT / "enumerate_pairs.jsonl").read_text().splitlines())
    )
    summary = records.pop()
    dual = tuple(
        next(
            v
            for v in range(32)
            if all((v & t).bit_count() % 2 == (i == j) for j, t in enumerate(TARGET))
        )
        for i in S
    )
    assert tuple(summary["target"]) == TARGET and tuple(summary["dual"]) == dual
    verify_schedule(summary["five"], 5, 9)
    verify_schedule(summary["four"], 6, 12)
    starts = (
        tuple(33 * i for i in UNIT),
        tuple(a + 32 * b for a, b in zip(TARGET, dual)),
    )
    desc = list(descriptions())
    assert len(set(desc)) == len(desc) == 133651
    assert summary["counts"] == [len(desc)] * 2
    cost = [2 * sum(map(len, d)) for d in desc]
    p = [simulate(starts[0], d)[0] for d in desc]
    # Inverted bitmaps: intersect five unions instead of choosing a tie rule.
    raw = defaultdict(lambda: bytearray((len(desc) + 7) // 8))
    for index, cut in enumerate(p):
        for i, row in enumerate(cut):
            for side in (0, 1):
                raw[i, side, value(row, side)][index // 8] |= 1 << (index % 8)
    index = {k: int.from_bytes(v, "little") for k, v in raw.items()}
    histogram, low, four = Counter(), Counter(), Counter()
    for j, right in enumerate(desc):
        q = simulate(starts[1], right)[0]
        bits = -1
        for i, row in enumerate(q):
            bits &= index.get((i, 0, row & 31), 0) | index.get((i, 1, row >> 5), 0)
            if not bits:
                break
        while bits:
            k = (bits & -bits).bit_length() - 1
            bits &= bits - 1
            pair = (desc[k], right)
            if p[k] == q:
                four[pair] += 1
                for l, u, paths in pair:
                    assert len(l) == len(u) == 2 and len(paths) == 1
                    assert paths[0][0] != paths[0][1]
            fee = cost[k] + cost[j] + sum(a != b for a, b in zip(p[k], q))
            histogram[fee] += 1
            if fee < 18:
                low[fee, *pair, verify_pair(starts, pair, p[k], q)] += 1
    assert four and four == Counter(
        tuple(map(normalize, pair)) for pair in summary["four_pairs"]
    )
    assert histogram == {int(k): v for k, v in summary["histogram"].items()}
    assert low == Counter(
        (fee, normalize(l), normalize(r), tuple(names)) for fee, l, r, names in records
    )
    totals = Counter(name for *_, names in low.elements() for name in names)
    assert set(summary["survivors"]) == {
        "external",
        "union",
        "spare",
        "forced",
        "idle",
        "loose",
    }
    assert all(totals[k] == v for k, v in summary["survivors"].items())
    assert not totals["external"] and len(records) == 1655
    assert [histogram[k] for k in range(15, 18)] == [97, 52, 1506]
    print(
        json.dumps(
            dict(
                checked=sum(histogram.values()),
                low=len(records),
                equal=four.total(),
                survivors=summary["survivors"],
            )
        )
    )


if __name__ == "__main__":
    main()
