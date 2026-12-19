"""Check archived gate lists on Bell pairs against the row-mask specification."""

from hashlib import sha256
import json
from pathlib import Path
import sys

from qiskit import QuantumCircuit
from qiskit.quantum_info import Statevector


TOL = 1e-12
SEARCH = "070f46a01084f91809ec6b6c4c9d298acc65fdd588a4db2a532ea23be94d3c0e"
CENSUS = "f777c8a3930c9825ed9e1e18c510f5e3eff728a5d7224327958c8716324a5976"


def report(**row):
    print(json.dumps(row, separators=(",", ":")), flush=True)


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def load(path, digest):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == digest, "hash", path)
    return list(map(json.loads, raw.splitlines()))


def error(rows, width, layers, fault=None):
    qc = QuantumCircuit(2 * width)
    for i in range(width):
        qc.h(i + width)
        qc.cx(i + width, i)
    for layer in layers:
        used = {w for gate in layer for w in gate}
        require(
            len(used) == 2 * len(layer) and used <= set(range(width)), "layer", layer
        )
        for i, j in layer:
            qc.cx(i, j)
    if fault == "phase":
        qc.z(5)
    if fault == "return":
        qc.cx(0, 5)
    actual = Statevector.from_instruction(qc).data
    # Directly construct the ideal amplitudes. No circuit or matrix search.
    dimension = 1 << width
    expected = [0.0] * (dimension * dimension)
    for x in range(dimension):
        y = x & ~31
        for k, mask in enumerate(rows):
            if (mask & x).bit_count() % 2 == 1:
                y |= 1 << k
        expected[(x << width) + y] = dimension**-0.5
    return max(float(abs(a - b)) for a, b in zip(actual, expected, strict=True))


def controls(initial):
    rows, layers = initial["rows"], initial["borrowed"]
    require(layers[-1][-1] == [5, 1], "control gate")
    missing = layers[:-1] + [layers[-1][:-1]]
    good = error(rows, 6, layers)
    negative = dict(
        data=error(rows, 6, missing),
        phase=error(rows, 6, layers, "phase"),
        restore=error(rows, 6, layers, "return"),
    )
    require(good <= TOL and all(x > TOL for x in negative.values()), "controls")
    report(control=good, rejected=negative)


def verify(sample, label):
    rows = sample["rows"]
    require(len(rows) == 5 and all(0 < r < 32 for r in rows), "row masks")
    errors = []
    for name, width, depth, gates in (
        ("data", 5, 5, sample.get("g5", 9)),
        ("borrowed", 6, 4, sample.get("g4", 12)),
    ):
        circuit = sample[name]
        require(len(circuit) == depth and sum(map(len, circuit)) == gates, "resources")
        delta = error(rows, width, circuit)
        require(delta <= TOL, "amplitudes", label, name, delta)
        errors.append(delta)
    report(case=label, rows=rows, data_error=errors[0], borrowed_error=errors[1])
    return max(errors)


if __name__ == "__main__":
    source = Path(sys.argv[1])
    initial = load(source / "search.jsonl", SEARCH)[-1]
    records = load(source / "census.jsonl", CENSUS)
    (recomputed,) = [r["example"] for r in records if "example" in r]
    representatives = [r for r in records if "orbit" in r]
    require(initial["rows"] == recomputed["rows"] == [22, 5, 6, 23, 24], "goal")
    require([r["orbit"] for r in representatives] == list(range(1, 17)), "orbits")
    controls(initial)
    errors = [verify(initial, "initial"), verify(recomputed, "recomputed")]
    errors.extend(verify(r, r["orbit"]) for r in representatives)
    report(exports=2 * len(errors), max_error=max(errors), tolerance=TOL)
