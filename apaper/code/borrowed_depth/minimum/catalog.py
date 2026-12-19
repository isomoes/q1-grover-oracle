"""Data-only diameters up to four wires and remaining depth candidates."""

from itertools import permutations
import json
from pathlib import Path
import sys


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def log(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def matchings(wires):
    if not wires:
        yield ()
        return
    i, *rest = wires
    yield from matchings(rest)
    for k, j in enumerate(rest):
        for layer in matchings(rest[:k] + rest[k + 1 :]):
            yield ((i, j),) + layer
            yield ((j, i),) + layer


def step(rows, layer):
    new = list(rows)
    for i, j in layer:
        new[j] ^= rows[i]
    return tuple(new)


def replay(rows, layers):
    n = len(rows)
    out = list(range(1 << n))
    for layer in layers:
        ends = {i for gate in layer for i in gate}
        check(ends <= set(range(n)) and len(ends) == 2 * len(layer), "matching")
        for i, j in layer:
            out = [y ^ (((y >> i) & 1) << j) for y in out]
    for x, y in enumerate(out):
        for j, mask in enumerate(rows):
            check((y >> j) & 1 == (x & mask).bit_count() % 2, "output", x, y, rows)


def orbit(rows, word):
    """Produce all group images via layer transformations."""
    n = len(rows)
    unit = tuple(1 << i for i in range(n))
    images = set()
    for labels in permutations(range(n)):
        for sequence in (word, word[::-1]):
            for reverse in (False, True):
                m = unit
                for layer in sequence:
                    m = step(
                        m,
                        (
                            (labels[b], labels[a])
                            if reverse
                            else (labels[a], labels[b])
                            for a, b in layer
                        ),
                    )
                images.add(m)
    check(rows in images, rows)
    return images


def catalog(n, previous):
    layers = tuple(matchings(list(range(n))))
    check(len(set(layers)) == len(layers) == (1, 3, 7, 25)[n - 1], n)
    unit = tuple(1 << i for i in range(n))
    paths = {unit: ()}
    added, frontier = [1], [unit]
    for _ in range(10):
        fresh = []
        for rows in frontier:
            for layer in layers:
                nxt = step(rows, layer)
                if nxt not in paths:
                    paths[nxt] = paths[rows] + (layer,)
                    fresh.append(nxt)
                check(abs(len(paths[nxt]) - len(paths[rows])) <= 1, rows, nxt)
        if not fresh:
            break
        added.append(len(fresh))
        frontier = fresh
    order = 1
    for i in range(n):
        order *= (1 << n) - (1 << i)
    check(len(paths) == order, n, len(paths), order)
    if n == 1:
        check(paths == {unit: ()}, n)
    if n == 2:
        check(len(paths[(2, 1)]) == 3, "SWAP")
    check([sum(added[: d + 1]) for d in range(1, 5)] == previous, n)
    for m, word in paths.items():
        replay(m, word)
    seen = set()
    groups = [0] * len(added)
    residual = []
    for m in sorted(paths):
        if m in seen:
            continue
        group = orbit(m, paths[m])
        d = len(paths[m])
        check(not group & seen and all(len(paths[t]) == d for t in group), m)
        groups[d] += 1
        seen.update(group)
        if d > 5:
            residual.append(
                dict(n=n, depth=d, size=len(group), rows=m, witness=paths[m])
            )
    check(seen == set(paths), n)
    log(n=n, size=order, new_maps=added, new_orbits=groups, residual=len(residual))
    for item in residual:
        log(**item)


if __name__ == "__main__":
    old = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
    baseline = {r["n"]: r["data_reachable"] for r in old if "data_reachable" in r}
    for width in range(1, 5):
        catalog(width, baseline[width])
