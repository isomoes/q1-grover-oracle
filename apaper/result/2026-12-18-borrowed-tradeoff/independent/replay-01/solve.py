"""Count four matching layers, with arbitrary fixed labels."""

import itertools
import json
import sys
from collections import Counter
from pathlib import Path


def matchings(free):
    if not free:
        yield ()
        return
    i, *rest = free
    yield from matchings(rest)
    for j in rest:
        for tail in matchings([x for x in rest if x != j]):
            yield ((i, j),) + tail
            yield ((j, i),) + tail


def step(rows, layer, dual=False):
    out = list(rows)
    for c, t in layer:
        if dual:
            c, t = t, c
        out[t] ^= rows[c]
    return tuple(out)


def identity(n):
    return tuple(1 << i for i in range(n))


def reciprocal(rows):
    return tuple(
        next(
            x
            for x in range(1 << len(rows))
            if tuple((x & y).bit_count() % 2 for y in rows)
            == tuple(int(i == j) for j in range(len(rows)))
        )
        for i in range(len(rows))
    )


def index(states, n):
    # One bit per first matching. Include both unchanged and updated rows.
    masks = [
        [bytearray((len(states) + 7) // 8) for _ in range(1 << n)] for _ in range(n)
    ]
    for k, rows in enumerate(states):
        b, bit = k >> 3, 1 << (k & 7)
        for table, x in zip(masks, rows):
            table[x][b] |= bit
            for y in rows:
                if y != x:
                    table[x ^ y][b] |= bit
    return [[int.from_bytes(v, "little") for v in table] for table in masks]


def complete(left, right, labels):
    # Each row of A L fixes the incoming B gate (if any) at that row.
    def extend(free, a, b, occupied):
        if not free:
            yield a, b
            return
        t, *rest = free
        for c in [None] + rest:
            remaining = rest if c is None else [x for x in rest if x != c]
            for gate in [()] if c is None else [((c, t),), ((t, c),)]:
                used, edges = occupied, b
                for i in [t] if c is None else [t, c]:
                    delta = left[i] ^ right[i]
                    if gate and i == gate[0][1]:
                        delta ^= left[gate[0][0]]
                    if delta:
                        j = labels.get(delta)
                        if j is None or i == j or used & ((1 << i) | (1 << j)):
                            break
                        edges += ((j, i),)
                        used |= (1 << i) | (1 << j)
                else:
                    yield from extend(remaining, a + gate, edges, used)

    yield from extend(range(len(left)), (), (), 0)


def canonical(schedule):
    return tuple(tuple(sorted(map(tuple, layer))) for layer in schedule)


class Engine:
    def __init__(self, n):
        self.n = n
        self.layers = list(matchings(range(n)))
        self.left = [step(identity(n), l) for l in self.layers]
        self.p = index(self.left, n)
        self.d = index([step(identity(n), l, True) for l in self.layers], n)

    def solve(self, target):
        dual = reciprocal(target)
        counts = Counter()
        best, witnesses, survivors = 100, [], 0
        for r in self.layers:
            s, z = step(target, r), step(dual, r, True)
            mask = -1 if self.n else 1
            for i in range(self.n):
                mask &= self.p[i][s[i]] | self.d[i][z[i]]
                if not mask:
                    break
            if not mask:
                continue
            labels = {x: i for i, x in enumerate(s)}
            survivors += mask.bit_count()
            while mask:
                k = mask.bit_length() - 1
                mask ^= 1 << k
                for a, b in complete(self.left[k], s, labels):
                    seq = self.layers[k], a, b, r
                    g = sum(map(len, seq))
                    counts[g] += 1
                    if g < best:
                        best, witnesses = g, []
                    if g == best:
                        witnesses.append(canonical(seq))
        assert len(witnesses) == len(set(witnesses))
        return dict(
            hist=dict(counts),
            optimal=witnesses,
            pairs=len(self.layers) ** 2,
            survivors=survivors,
            minimum=min(counts, default=None),
            number=len(witnesses),
            width=self.n,
            rows=target,
        )


def bases(n, prefix=(), span=frozenset({0})):
    if len(prefix) == n:
        yield prefix
        return
    for x in range(1 << n):
        if x not in span:
            yield from bases(n, prefix + (x,), span | {x ^ y for y in span})


def control(n):
    # Independent subset generator, then direct forward traversal.
    edges = list(itertools.permutations(range(n), 2))
    layers = [
        g
        for k in range(n // 2 + 1)
        for g in itertools.combinations(edges, k)
        if len(set(itertools.chain(*g))) == 2 * k
    ]
    engine = Engine(n)
    assert len(layers) == len(engine.layers)
    assert set(layers) == {tuple(sorted(l)) for l in engine.layers}
    ref = Counter()
    for seq in itertools.product(layers, repeat=4):
        rows = list(identity(n))
        for group in seq:
            for c, t in group:
                rows[t] ^= rows[c]
        ref[tuple(rows), sum(map(len, seq))] += 1
    total = reached = checked = 0
    for m in bases(n):
        checked += 1
        h = engine.solve(m)["hist"]
        assert h == {g: ref[m, g] for g in range(2 * n + 1) if ref[m, g]}
        total += sum(h.values())
        reached += bool(h)
    assert total == len(layers) ** 4
    print(n, len(layers), checked, reached, total, flush=True)


def load(part):
    lines = Path(f"part-{part}.jsonl").read_text().splitlines()
    (row,) = [x for x in map(json.loads, lines) if "candidate" in x]
    assert len(row["matrix"]) == 8 and all(0 < x < 256 for x in row["matrix"])
    return row


def verify(rows, seq):
    n = len(rows)
    assert len(seq) == 4
    for layer in seq:
        wires = list(itertools.chain(*layer))
        assert len(set(wires)) == 2 * len(layer) and set(wires) <= set(range(n))
    for x in range(1 << n):
        y = x
        for layer in seq:
            for c, t in layer:
                y ^= ((y >> c) & 1) << t
        assert y == sum(((x & m).bit_count() % 2) << i for i, m in enumerate(rows))


def cases(part):
    row = load(part)
    for key, extra, cost in [("pure", [], 16), ("four", [256], 15)]:
        seq = row[key]
        rows = tuple(row["matrix"] + extra)
        verify(rows, seq)
        assert sum(map(len, seq)) == cost
        yield rows, canonical(seq), cost


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    arg = sys.argv[1]
    if arg == "control":
        for part in ("09", "18", "21", "23", "25"):
            for rows, _, cost in cases(part):
                print(part, len(rows), cost, 1 << len(rows), flush=True)
        for n in range(5):
            control(n)
    else:
        for rows, original, cost in cases(arg):
            result = Engine(len(rows)).solve(rows)
            assert result["hist"].get(cost)
            if result["minimum"] == cost:
                assert original in result["optimal"]
            for seq in result["optimal"]:
                verify(rows, seq)
            print(json.dumps(result, sort_keys=True), flush=True)
