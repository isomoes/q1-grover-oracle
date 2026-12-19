"""Read frozen output without importing any search code."""

import json
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

assert Path("status").read_text().strip() == "0"
lines = Path("raw.out").read_text().splitlines()
assert len(lines) == 8
assert lines[2:6] == ["0 1 1 1 1", "1 1 1 1 1", "2 3 6 6 81", "3 7 168 142 2401"]
for i, n in enumerate((9, 10)):
    seed, result = map(json.loads, (lines[i], lines[6 + i]))
    target = [81, 27, 141, 55, 80, 47, 64, 128, 384, 512][:n]
    assert result["rows"] == target == seed["rows"]
    layers = sum(
        factorial(n) // (factorial(n - 2 * k) * factorial(k)) for k in range(n // 2 + 1)
    )
    assert result["width"] == n and layers**2 == result["pairs"]
    hist = {int(k): v for k, v in result["hist"].items()}
    assert all(0 <= g <= 4 * (n // 2) and count > 0 for g, count in hist.items())
    assert min(hist) == result["minimum"]
    assert hist[min(hist)] == result["number"] == len(result["optimal"])
    assert seed["cost"] == 16 - i and seed["cost"] in hist
    assert seed["inputs"] == 1 << n
    unique = set()
    for j, seq in enumerate([seed["lifted"]] + result["optimal"]):
        assert len(seq) == 4
        assert sum(map(len, seq)) == (min(hist) if j else seed["cost"])
        rows = [1 << k for k in range(n)]
        for layer in seq:
            free = set(range(n))
            for c, t in layer:
                free.remove(c)
                free.remove(t)
                rows[t] ^= rows[c]
        assert rows == target
        key = tuple(tuple(sorted(map(tuple, layer))) for layer in seq)
        if j:
            assert key not in unique
            unique.add(key)
        else:
            initial = key
    assert min(hist) < seed["cost"] or initial in unique
    print(n, layers, layers**2, result["survivors"], sorted(hist.items()), len(unique))
