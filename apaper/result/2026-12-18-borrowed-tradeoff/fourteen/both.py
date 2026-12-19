"""Post-hit independent count at both widths. Run from fourteen/."""

import json
from pathlib import Path
import resource
import sys

sys.path.insert(0, "a1")
import solve

if not __debug__:
    raise ValueError("Assertions required")
resource.setrlimit(resource.RLIMIT_AS, (2_000_000_000, 2_000_000_000))
for n in range(4):
    solve.control(n)
records = list(map(json.loads, Path("a1/search.out").read_text().splitlines()))
(hit,) = [item for item in records if "matrix" in item]
for n, key, ext, cost in [(8, "pure", [], 15), (9, "four", [256], 14)]:
    rows = tuple(hit["matrix"] + ext)
    dual = tuple(hit["inverseTranspose"] + ext)
    assert dual == solve.reciprocal(rows)
    seq = hit[key]
    solve.verify(rows, seq)
    solve.verify(dual, [[(b, a) for a, b in layer] for layer in seq])
    assert sum(map(len, seq)) == cost
    result = solve.Engine(n).solve(rows)
    print(json.dumps(result, separators=(",", ":")), flush=True)
    assert result["hist"].get(cost)
    if n == 8:
        assert (
            json.loads(json.dumps(result))
            == records[records.index(hit) + 1]["independent"]
        )
    if result["minimum"] == cost:
        assert solve.canonical(seq) in result["optimal"]
