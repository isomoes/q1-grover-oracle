"""Validate lifted witnesses independently and count labeled schedules."""

import json
from pathlib import Path

from solve import Engine, canonical, control

if not __debug__:
    raise RuntimeError("Assertions required")


def audit(rows, seq, cost):
    n = len(rows)
    assert len(seq) == 4 and sum(map(len, seq)) == cost
    for layer in seq:
        used = set()
        for c, t in layer:
            assert 0 <= c < n and 0 <= t < n
            used.update([c, t])
        assert len(used) == 2 * len(layer)
    for x in range(1 << n):
        bits = [(x >> i) & 1 for i in range(n)]
        for layer in seq:
            before = bits.copy()
            for c, t in layer:
                bits[t] ^= before[c]
        assert bits == [(x & row).bit_count() & 1 for row in rows]


def lifted():
    target = [81, 27, 141, 55, 80, 47, 64, 128, 384]
    pure, borrowed = [
        json.loads(line)["optimal"][0]
        for line in Path("both.out").read_text().splitlines()
        if line.startswith("{")
    ]
    pure[-1].append([7, 8])
    for layer in borrowed:
        for edge in layer:
            edge[:] = [9 if i == 8 else i for i in edge]
    borrowed[0].append([7, 8])
    return [(target, pure, 16), (target + [512], borrowed, 15)]


cases = lifted()
for rows, seq, cost in cases:
    audit(rows, seq, cost)
    print(json.dumps(dict(inputs=1 << len(rows), cost=cost, lifted=seq, rows=rows)))
for n in range(4):
    control(n)
for rows, seq, cost in cases:
    result = Engine(len(rows)).solve(rows)
    assert result["hist"][cost] > 0
    best = result["minimum"]
    assert result["number"] == result["hist"][best]
    assert best < cost or canonical(seq) in result["optimal"]
    for optimal in result["optimal"]:
        audit(rows, optimal, best)
    print(json.dumps(result, sort_keys=True))
