"""Reproduce the bounded conformance and optimality checks in result/2026-12-18-path-cx."""

from itertools import product
import json
import sys

from qiskit import QuantumCircuit
from qiskit.quantum_info import Statevector

import search
import synthesis


TOL = 1e-12


def basis_ok(labels, word):
    d = len(labels) + 1
    zeros = sum(1 << i for i, c in enumerate(labels, 1) if c == "Z")
    plus = sum(1 << i for i, c in enumerate(labels, 1) if c == "P")
    outputs = set()
    for value in range(1 << (d + 1)):
        if value & zeros:
            continue
        actual = value
        for i in word:
            if not 0 <= i < d:
                return False
            actual ^= ((actual >> i) & 1) << (i + 1)
        ideal = value ^ ((value & 1) << d)
        if (actual ^ ideal) & ~plus or actual in outputs:
            return False
        outputs.add(actual)
    return True


def amplitudes(labels, word=None, phase_fault=False):
    """Bell references test data/borrowed inputs coherently. None = ideal CX."""
    d = len(labels) + 1
    logical = [0, d] + [i for i, c in enumerate(labels, 1) if c == "D"]
    qc = QuantumCircuit(d + 1 + len(logical))
    for ref, i in enumerate(logical, d + 1):
        qc.h(ref)
        qc.cx(ref, i)
    for i, c in enumerate(labels, 1):
        if c == "P":
            qc.h(i)
    if word is None:
        qc.cx(0, d)
    else:
        for i in word:
            qc.cx(i, i + 1)
    if phase_fault:
        qc.z(1)
    return Statevector.from_instruction(qc).data


def error(actual, ideal):
    return float(max(abs(actual - ideal)))


def controls():
    clean, dirty = (0, 1, 0), (0, 1, 0, 1)
    ideal = amplitudes("D")
    wrong_data = error(amplitudes("D", clean), ideal)
    wrong_phase = error(amplitudes("D", dirty, phase_fault=True), ideal)
    if not (
        basis_ok("Z", clean)
        and basis_ok("D", dirty)
        and not basis_ok("D", clean)
        and error(amplitudes("D", dirty), ideal) <= TOL
        and wrong_data > TOL
        and wrong_phase > TOL
    ):
        raise RuntimeError("validity controls failed")
    return {"wrong_data": wrong_data, "wrong_phase": wrong_phase}


def check(labels, dist, frontiers):
    d = len(labels) + 1
    ideal = amplitudes(labels)
    words, counts = {}, []
    worst = 0.0
    for cost, center in synthesis.costs(labels):
        word = synthesis.circuit(labels, center)
        actual = tuple(word.count(i) for i in range(d))
        if not basis_ok(labels, word) or actual != synthesis.profile(labels, center):
            raise RuntimeError(("invalid word/profile", labels, center, word))
        delta = error(amplitudes(labels, word), ideal)
        if not delta <= TOL or cost != len(word):
            raise RuntimeError(
                ("amplitudes or count", labels, center, word, delta, cost)
            )
        worst = max(worst, delta)
        words["%s%d" % center] = word
        counts.append(actual)

    witness = search.shortest(labels, dist)
    if not basis_ok(labels, witness):
        raise RuntimeError(("invalid search witness", labels, witness))
    profiles = search.minimal(counts)
    search_profiles = None
    if frontiers is not None:
        search_profiles = search.minimal(
            v for matrix in search.accepting(labels) for v in frontiers[matrix]
        )
    a, b = synthesis.flags(labels)
    both = sum(x and y for x, y in zip(a, b))
    single = any(not (x or y) for x, y in zip(a, b))
    predicted, _ = min(synthesis.costs(labels))
    row = dict(
        labels=labels,
        predicted=predicted,
        bfs=len(witness),
        witness=witness,
        local_bound=2 * d + 2 * both - single,
        words=words,
        profiles=profiles,
        search_profiles=search_profiles,
        max_error=worst,
    )
    print(json.dumps(row, separators=(",", ":")), flush=True)
    if predicted != len(witness) or (
        frontiers is not None and profiles != search_profiles
    ):
        raise RuntimeError(("counterexample", row))
    return len(words)


def main(mode):
    print(json.dumps({"controls": controls()}), flush=True)
    cases = words = checked_frontiers = 0
    for d in range(1, {"smoke": 4, "full": 7}[mode]):
        dist = search.distances(d)
        frontiers = search.frontiers(d) if d <= 5 else None
        print(json.dumps({"d": d, "matrices": len(dist), "diameter": max(dist)}))
        for symbols in product("ZPD", repeat=d - 1):
            words += check("".join(symbols), dist, frontiers)
            cases += 1
            checked_frontiers += frontiers is not None
    print(
        json.dumps(
            dict(mode=mode, cases=cases, words=words, frontiers=checked_frontiers)
        )
    )


if __name__ == "__main__":
    main(sys.argv[1])
