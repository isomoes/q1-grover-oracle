"""Read-only evidence checks. Run from repository root."""

import hashlib
import json
import tarfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path("apaper/result/2026-12-18-borrowed-tradeoff/independent")
code = Path(__file__).resolve().parent
first, replay = root / "attempt-01", root / "replay-01"
assert hashlib.sha256((root / "source.tar.gz").read_bytes()).hexdigest() == (
    "ee3688fb7becd8b5d548e35468537691fa3d21a86919990ed464a8866be9f103"
)
with tarfile.open(root / "source.tar.gz") as archive:
    for item in archive:
        name = item.name
        data = archive.extractfile(item).read()
        assert data == (first / name).read_bytes() == (replay / name).read_bytes()
        # The historical parallel launcher, freeze script and original audit
        # are pinned by the archive digest; the solver must still match.
        if name == "solve.py":
            assert data == (code / name).read_bytes()
        if name.endswith(".jsonl"):
            assert data == (root.parent / "attempt-01/workspace" / name).read_bytes()
        if name.endswith(".md"):
            assert data == (root / name).read_bytes()
for line in (first / "SHA256SUMS").read_text().splitlines():
    h, name = line.split()
    assert hashlib.sha256((first / name).read_bytes()).hexdigest() == h
for part in ("control", "09", "18", "21", "23", "25"):
    for suffix in ("out", "err", "status"):
        path = f"logs/{part}.{suffix}"
        raw = (first / path).read_bytes()
        assert raw == (replay / path).read_bytes()
        if suffix != "out":
            assert raw == (b"" if suffix == "err" else b"0\n")
    if part == "control":
        continue
    (source,) = [
        v
        for v in map(
            json.loads, (first / f"part-{part}.jsonl").read_text().splitlines()
        )
        if "candidate" in v
    ]
    results = list(
        map(json.loads, (first / f"logs/{part}.out").read_text().splitlines())
    )
    assert len(results) == 2
    for n, result, key, size in zip((8, 9), results, ("pure", "four"), (5937, 26785)):
        rows = source["matrix"] + ([256] if n == 9 else [])
        assert (
            result["rows"] == rows
            and result["width"] == n
            and result["pairs"] == size**2
        )
        hist = {int(k): v for k, v in result["hist"].items()}
        g = min(hist)
        assert result["minimum"] == g and result["number"] == hist[g] == len(
            result["optimal"]
        )
        assert len(set(map(str, result["optimal"]))) == hist[g]
        for seq, cost in [(source[key], 24 - n)] + [(s, g) for s in result["optimal"]]:
            assert len(seq) == 4 and sum(map(len, seq)) == cost
            for layer in seq:
                assert len({i for pair in layer for i in pair}) == 2 * len(layer)
            for x in range(1 << n):
                bits = list(map(int, reversed(f"{x:0{n}b}")))
                for layer in seq:
                    for c, t in layer:
                        assert 0 <= c < n and 0 <= t < n
                        bits[t] ^= bits[c]
                assert bits == [(x & r).bit_count() % 2 for r in rows]
        print(part, n, g, hist[g], hist, result["survivors"])
