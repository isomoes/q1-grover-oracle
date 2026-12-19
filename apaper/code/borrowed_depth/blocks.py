"""Test the two principal-block equations in theory/borrowed-blocks.md.

A local choice is a pair of internal matchings plus the two-step paths
that leave and return to the block. External width and action are arbitrary.
"""

from hashlib import sha256
import json
from math import comb, factorial
import sys


IDENTITY = (1, 2, 4, 8, 16)
WIRES = tuple(range(len(IDENTITY)))
CENSUS = "f777c8a3930c9825ed9e1e18c510f5e3eff728a5d7224327958c8716324a5976"


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def report(**row):
    print(json.dumps(row, separators=(",", ":")), flush=True)


def targets(filename):
    with open(filename, "rb") as f:
        raw = f.read()
    require(sha256(raw).hexdigest() == CENSUS, "census hash")
    rows = [json.loads(line) for line in raw.splitlines()]
    samples = [r["example"] for r in rows if "example" in r]
    orbits = [r for r in rows if "orbit" in r]
    require(
        len(samples) == 1 and [r["orbit"] for r in orbits] == list(range(1, 17)),
        "census records",
    )
    return samples + orbits


def inside(wires):
    """Yield an internal directed matching and the unused wires."""
    if not wires:
        yield (), ()
        return
    i, rest = wires[0], wires[1:]
    for layers, unused in inside(rest):
        yield layers, (i,) + unused
    for k, j in enumerate(rest):
        for layers, unused in inside(rest[:k] + rest[k + 1 :]):
            yield ((i, j),) + layers, unused
            yield ((j, i),) + layers, unused


def paths(left, right):
    """(i,j,True) means i→a→j; False means j→a→i in reverse time."""
    if not left:
        yield ()
        return
    i, rest = left[0], left[1:]
    yield from paths(rest, right)
    for k, j in enumerate(right):
        for tail in paths(rest, right[:k] + right[k + 1 :]):
            yield ((i, j, True),) + tail
            yield ((i, j, False),) + tail


def replay(layers, width):
    """Run the actual CNOTs on all input coefficients, including outside."""
    rows = [1 << i for i in range(width)]
    for layer in layers:
        used = {i for gate in layer for i in gate}
        require(
            len(used) == len(layer) * 2 and all(0 <= i < width for i in used),
            "not a matching",
            layer,
        )
        for i, j in layer:
            rows[j] ^= rows[i]
    return tuple(rows)


def projection(layers, width):
    def project(word):
        return tuple(r & 31 for r in replay(word, width)[:5])

    return project(layers), project(layers[::-1])


def local_choices():
    """Enumerate (2), and check it against an explicit fresh-wire model."""
    layers = list(inside(WIRES))
    require(len(set(layers)) == len(layers) == 81, "internal matching count")
    choices = {}
    for first, left in layers:
        for second, right in layers:
            f0, g0 = projection((first, second), 5)
            a, b = len(left), len(right)
            expected = sum(
                comb(a, t) * comb(b, t) * factorial(t) * 2**t
                for t in range(min(a, b) + 1)
            )
            seen = set()
            for p in paths(left, right):
                require(p not in seen, "duplicate", p)
                seen.add(p)
                f, g = list(f0), list(g0)
                l, u = list(first), list(second)
                for x, (i, j, forward) in enumerate(p, 5):
                    l.append((i, x) if forward else (x, i))
                    u.append((x, j) if forward else (j, x))
                    if forward:
                        f[j] ^= 1 << i
                    else:
                        g[i] ^= 1 << j
                key = tuple(f), tuple(g)
                require(key == projection((l, u), 5 + len(p)), "principal blocks", l, u)
                choices.setdefault(key, []).append((first, second, p))
            require(len(seen) == expected, "path count", left, right)
    return choices


def product(a, b):
    """Row masks for the composition a after b, allowing singular maps."""
    result = []
    for row in a:
        value = 0
        while row:
            low = row & -row
            value ^= b[low.bit_length() - 1]
            row -= low
        result.append(value)
    return tuple(result)


def check_sample(sample, choices):
    m = tuple(sample["rows"])
    layers = sample["borrowed"]
    require(len(layers) == 4 and replay(layers, 6) == m + (32,), "bad witness", m)
    fp, gp = projection(layers[:2], 6)
    fq, gq = projection(layers[:1:-1], 6)
    require(
        (fp, gp) in choices
        and (fq, gq) in choices
        and fp == product(fq, m)
        and gq == product(m, gp),
        "sample equations",
        m,
    )


def rigid(option):
    l, u, p = option
    return len(l) == len(u) == 2 and len(p) == 1 and p[0][0] != p[0][1]


def compatible(m, choices):
    """Count ordered pairs P,Q. Multiplicities matter even for equal (F,G)."""
    left = {}
    for (f, g), options in choices.items():
        key = f, product(m, g)
        require(key not in left, "singular target", m)
        left[key] = options
    count = bad_p = bad_q = 0
    example = failure = None
    for (f, g), endings in choices.items():
        starts = left.get((product(f, m), g), ())
        for p in starts:
            for q in endings:
                count += 1
                bad_p += not rigid(p)
                bad_q += not rigid(q)
                if not rigid(p) and failure is None:
                    failure = p, q
                if example is None:
                    example = p, q
    require(count > 0, "no compatible choices", m)
    return dict(pairs=count, bad_P=bad_p, bad_Q=bad_q, witness=failure or example)


if __name__ == "__main__":
    samples = targets(sys.argv[1])
    choices = local_choices()
    for sample in samples:
        check_sample(sample, choices)
    control = compatible(IDENTITY, choices)
    require(control["bad_P"] > 0, "identity control")
    report(
        choices=sum(map(len, choices.values())),
        signatures=len(choices),
        witnesses_checked=len(samples),
        identity=control,
    )
    for sample in samples:
        m = tuple(sample["rows"])
        report(orbit=sample.get("orbit", "initial"), rows=m, **compatible(m, choices))
