"""Read-only integrity, replay and independent histogram check. Use python3 -B."""

import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Assertions required")
root = Path("apaper/result/2026-12-18-borrowed-tradeoff/fourteen")
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, path = line.split()
    assert hashlib.sha256((root / path).read_bytes()).hexdigest() == digest, path
attempts = [root / name for name in sys.argv[1:]]
assert len(attempts) == 2
for folder in attempts:
    meta = json.loads((folder / "meta.json").read_text())
    assert [x["exit"] for x in meta["steps"]] == [0, 0]
    assert meta["steps"][-1]["elapsed"] <= 2700
    assert set(meta["sources"]) == {
        "control.json",
        "search.py",
        "width.py",
        "cut.cpp",
        "protocol.md",
        "check.py",
        "solve.py",
        "run.py",
    }
    for name, h in meta["sources"].items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == h
        assert (folder / name).read_bytes() == (attempts[0] / name).read_bytes()
    assert (folder / "search.out").read_bytes() == (
        attempts[0] / "search.out"
    ).read_bytes()
    for name in ("build.err", "build.out", "search.err"):
        assert not (folder / name).read_bytes()

sys.path.insert(0, str(attempts[0]))
import solve
from check import candidates

records = list(map(json.loads, (attempts[0] / "search.out").read_text().splitlines()))
assert [x[0] for x in records[0]["control"]] == [0, 1, 17, 16]
assert records[1] == {"passed": True}
end = records[-1]
assert end["complete"] or end["counts"][2] == 1
prefix = [0] * 4
seen = set()
for i, r in enumerate(records[2:], 2):
    if "prefix" in r:
        assert sum(r["prefix"]) == sum(prefix) + 65536
        assert all(x <= y for x, y in zip(prefix, r["prefix"], strict=True))
        prefix = r["prefix"]
    if "matrix" in r:
        m = tuple(r["matrix"])
        d = tuple(r["inverseTranspose"])
        assert len(m) == 8 and d == solve.reciprocal(m)
        g = r["minimum"]
        assert g in (15, 16) and g not in seen
        seen.add(g)
        for name, cost, ext in (("four", 14, (256,)), ("pure", g, ())):
            seq = r[name]
            assert sum(map(len, seq)) == cost
            solve.verify(m + ext, seq)
            solve.verify(d + ext, [[(b, a) for a, b in layer] for layer in seq])
        ref = solve.Engine(8).solve(m)
        assert json.loads(json.dumps(ref)) == records[i + 1]["independent"]
        assert ref["minimum"] == g and solve.canonical(r["pure"]) in ref["optimal"]
        print("verified", m, d, ref["hist"])
assert all(x <= y for x, y in zip(prefix, end["counts"], strict=True))
assert sum(end["counts"]) - sum(prefix) <= 65536
assert seen == {g for g in (15, 16) if end["counts"][g - 14]}
assert end == {"complete": True, "counts": [254407, 1, 0, 1416]}
denominator = (attempts[0] / "count.out").read_text().splitlines()
assert denominator[-1] == "total 255824"
assert sum(int(row.split()[1]) for row in denominator[:-1]) == sum(end["counts"])
(hit,) = [item for item in records if "matrix" in item]
for ordinal, (m, d, four, s, i) in enumerate(candidates(), 1):
    if ordinal == hit["ordinal"]:
        assert (s, i) == (hit["serial"], hit["middle"])
        assert list(m) == hit["matrix"] and list(d) == hit["inverseTranspose"]
        assert solve.canonical(four) == solve.canonical(hit["four"])
assert ordinal == sum(end["counts"]) and 0 < hit["ordinal"] <= ordinal
assert not (root / "both.err").read_bytes()
lines = (root / "both.out").read_text().splitlines()
assert (
    len(lines) == 6
    and json.loads(lines[4]) == records[records.index(hit) + 1]["independent"]
)
wide = solve.Engine(9).solve(tuple(hit["matrix"] + [256]))
assert json.loads(json.dumps(wide)) == json.loads(lines[5])
assert wide["minimum"] == 14 and solve.canonical(hit["four"]) in wide["optimal"]
print("verified width 9", wide["hist"])
print("consistent", end)
