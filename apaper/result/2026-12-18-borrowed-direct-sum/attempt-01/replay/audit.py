"""Read-only audit of a completed attempt; never import archived code."""

import hashlib
import json
from pathlib import Path
import re
import sys


def audit(name):
    if not __debug__ or not re.fullmatch(r"attempt-[0-9]{2}", name):
        raise ValueError("use an attempt name and enable assertions")
    record = (
        Path(__file__).resolve().parents[3] / "result/2026-12-18-borrowed-direct-sum"
    )
    path = record / name
    report = json.loads((path / "status.json").read_text())
    hashes = {
        str(p.relative_to(path)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in path.rglob("*")
        if p.is_file() and p != path / "status.json"
    }
    assert hashes == report["files"]
    sources = {"protocol.md"} | {
        f"{d}/{s}.py"
        for d in ("primary", "replay")
        for s in ("factor", "check", "test_factor", "run", "audit")
    }
    assert report["inputs"] == {k: hashes[k] for k in sources}
    for key in hashes:
        if key.startswith("primary/"):
            assert hashes[key] == hashes[key.replace("primary/", "replay/")]
    assert report["status"] == "passed"
    assert [(j["cwd"], j["command"][1:], j["timeout"]) for j in report["jobs"]] == [
        (d, ["-B", "test_factor.py", m], t)
        for d in ("primary", "replay")
        for m, t in (("controls", 30), ("census", 180))
    ]
    assert all(j["status"] == "passed" and j["exit"] == 0 for j in report["jobs"])
    base = path / "primary"
    for mode in ("controls", "census"):
        assert not (base / (mode + ".err")).read_bytes()
    controls = [
        json.loads(line) for line in (base / "controls.jsonl").read_text().splitlines()
    ]
    assert len(controls) == 11
    assert (
        len(controls[-1]["rejected_inputs"]) == 14
        and controls[-1]["rejected_mutations"] == 4
    )
    cases = {row["case"]: row for row in controls[:-1]}
    assert cases["rigid"]["result"]["borrowed"] == [[5]]
    for case in ("shift", "reverse", "mixed", "permuted"):
        assert cases[case]["counts"]["shifts"] == 1
    rows = [
        json.loads(line) for line in (base / "census.jsonl").read_text().splitlines()
    ]
    assert len(rows) == 5
    prev, size = 0, 1
    for n, row in enumerate(rows):
        assert (row["n"], row["layers"], row["counts"]["tables"]) == (n, size, size**4)
        assert row["counts"]["g"] == 4 * n * (n - 1) * ([1, 1, 1, 1, 3][n]) * size**3
        assert all(re.fullmatch("[a-f0-9]{64}", row[k]) for k in ("inputs", "outputs"))
        prev, size = size, size + 2 * n * prev
    for row in rows + controls[:-1]:
        c = row["counts"]
        assert c["g"] - c["h"] == c["p"] + c["u"] + c["c"] - c["r"]
        assert 0 <= 2 * c["r"] <= c["c"]
    print(name, "passed", sum(r["counts"]["tables"] for r in rows), "tables")


if __name__ == "__main__":
    audit(sys.argv[1])
