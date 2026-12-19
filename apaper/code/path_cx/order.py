"""Check the ordering corollaries with archived BFS witnesses, without synthesis."""

from itertools import product
import json
import sys

from check import TOL, amplitudes, basis_ok, error


def load(filename):
    with open(filename, encoding="utf-8") as f:
        rows = [r for r in map(json.loads, f) if "labels" in r]
    expected = ["".join(w) for n in range(6) for w in product("ZPD", repeat=n)]
    if [r["labels"] for r in rows] != expected:
        raise ValueError("missing, duplicate or reordered search records")
    lengths = [len(r["witness"]) for r in rows]
    if lengths != [r["bfs"] for r in rows]:
        raise ValueError("witness lengths disagree with BFS records")
    return {r["labels"]: r["witness"] for r in rows}


def contracts(s):
    return s, s.replace("P", "D"), s.replace("Z", "D")


def controls(words):
    for s, expected in {
        "": (1, 1, 1),
        "Z": (3, 3, 4),
        "P": (3, 4, 3),
        "D": (4, 4, 4),
        "ZDP": (8, 10, 10),
        "PDZ": (11, 11, 11),
    }.items():
        if tuple(len(words[t]) for t in contracts(s)) != expected:
            raise ValueError(("control", s))
    if (
        basis_ok("D", (0, 1, 0))
        or not error(amplitudes("D", (0, 1, 0)), amplitudes("D")) > TOL
    ):
        raise ValueError("missed incorrect use of a borrowed wire")
    print(json.dumps({"controls": "passed", "length_order": ["F", "Z only", "P only"]}))


def measure(words, s):
    ideal = amplitudes(s)
    lengths, worst = [], 0.0
    for t in contracts(s):
        word = words[t]
        delta = error(amplitudes(s, word), ideal)
        if not basis_ok(s, word) or not delta <= TOL:
            raise ValueError(("contract", s, t, word, delta))
        worst = max(worst, delta)
        lengths.append(len(word))
    z, p, q = (s.count(c) for c in "ZPD")
    c = 2 * len(s) + 1 + 2 * q
    z_only = c + 2 * p - (s != "" and s[-1] != "Z")
    p_only = c + 2 * z - (s != "" and s[0] != "P")
    if lengths[1:] != [z_only, p_only] or lengths[0] > min(lengths[1:]):
        raise ValueError(("single-promise optimum", s, lengths, z_only, p_only))
    return (z, p, q), lengths, worst


def summarize(inventory, data):
    z, p, q = inventory
    c, m = 2 * (z + p + q) + 1 + 2 * q, min(z, p)
    lo = c - (q > 0)
    hi = c + 2 * m if z + p else lo
    gain = 2 * m - 1 + (q > 0) if m else 0
    optimum = {s: f for s, (f, _, _) in data.items()}
    saved = {s: min(a, b) - f for s, (f, a, b) in data.items()}
    forward = "Z" * z + "D" * q + "P" * p
    backward = forward[::-1]
    if (
        min(optimum.values()) != lo
        or max(optimum.values()) != hi
        or max(saved.values()) != gain
        or optimum[forward] != lo
        or optimum[backward] != hi
        or saved[forward] != gain
        or saved[backward] != 0
    ):
        raise ValueError(("extrema", inventory, data, lo, hi, gain))
    return dict(
        z=z,
        p=p,
        q=q,
        low=lo,
        high=hi,
        max_saved=gain,
        improved=sum(k > 0 for k in saved.values()),
        lengths=data,
    )


def main(filename):
    words = load(filename)
    controls(words)
    groups, worst = {}, 0.0
    for s in words:
        inventory, lengths, delta = measure(words, s)
        groups.setdefault(inventory, {})[s] = lengths
        worst = max(worst, delta)
    improved = mixed = 0
    for inventory, data in groups.items():
        row = summarize(inventory, data)
        print(json.dumps(row, separators=(",", ":")), flush=True)
        improved += row["improved"]
        if row["p"] and row["z"]:
            mixed += len(data)
    print(
        json.dumps(
            dict(
                groups=len(groups),
                layouts=len(words),
                mixed=mixed,
                improved=improved,
                checks=3 * len(words),
                max_error=worst,
            )
        )
    )


if __name__ == "__main__":
    main(sys.argv[1])
