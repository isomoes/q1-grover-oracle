"""Look for a nine-wire, two-relay Probe.Certificate with shallow reach."""

import sys
from itertools import combinations, islice, permutations, product

from profiles import board, meet, witnesses
from propagate import expected, opposite
from refine import matchings, pairs_at, row
from saturated import shifted
from width import apply, dual, replay, report, require, unit


def cases(eight):
    rename = (0, 1, 4, 2, 3, 5, 6, 7, 8)
    data, _ = shifted(3, 2, 0)
    yield (
        "drop-third",
        tuple(
            tuple((rename[x], rename[y]) for x, y in layer)
            for layer in (data[0], data[1], data[3], data[4])
        ),
    )

    def edits(layer):
        yield layer
        for j, (x, y) in enumerate(layer):
            for gate in ((8, y), (x, 8)):
                yield layer[:j] + (gate,) + layer[j + 1 :]

    options = product(*(edits(layer) for layer in eight))
    ranked = sorted(options, key=lambda w: sum(a != b for a, b in zip(w, eight)))
    for i, layers in enumerate(ranked[1:81], 1):
        yield f"extend-{i}", layers


def extra(eight):
    tried = dict(cases(eight))
    base = tried["drop-third"]

    def choices(layer, blocked):
        (idle,) = set(range(9)) - blocked - {i for gate in layer for i in gate}
        yield layer
        for j, (a, b) in enumerate(layer):
            for gate in ((idle, b), (a, idle)):
                yield layer[:j] + (gate,) + layer[j + 1 :]

    candidates = set()
    for seed in (base, eight):
        edits = [
            choices(layer, {0, 1} if j % 2 == 0 else {2, 3})
            for j, layer in enumerate(seed)
        ]
        for l, u, v, r in product(*edits):
            if not {0, 1} <= dict(u).keys() or not {2, 3} <= {b for _, b in v}:
                continue
            if not {b for a, b in u if a < 2} <= {w for g in l for w in g}:
                continue
            if not {a for a, b in v if b in (2, 3)} <= {w for g in r for w in g}:
                continue
            candidates.add((l, u, v, r))
    candidates.difference_update(tried.values())
    ranked = []
    for layers in candidates:
        data = layers[:2] + (((0, 2), (1, 3)),) + layers[2:]
        m, h = apply(9, data), dual(9, data)
        if all(x != z or y != z for x, y, z in zip(m, h, unit(9))):
            ranked.append((-sum(x.bit_count() for x in m + h), layers, m))
    seen = set()
    for _, layers, m in sorted(ranked):
        if m not in seen:
            seen.add(m)
            yield f"extra-{len(seen)}", layers
            if len(seen) == 120:
                break


def repair(eight):
    seeds = dict(extra(eight))
    seen = set(seeds.values()) | set(dict(cases(eight)).values())
    ranked = []
    for name in ("extra-4", "extra-28"):
        seed = seeds[name]
        for j, layer in enumerate(seed):
            blocked = {0, 1} if j % 2 == 0 else {2, 3}
            for i, h in combinations(sorted(set(range(9)) - blocked), 2):
                swap = {i: h, h: i}
                new = tuple((swap.get(a, a), swap.get(b, b)) for a, b in layer)
                layers = seed[:j] + (new,) + seed[j + 1 :]
                if layers in seen:
                    continue
                seen.add(layers)
                l, u, v, r = layers
                if not {0, 1} <= dict(u).keys() or not {2, 3} <= {b for _, b in v}:
                    continue
                if not {b for a, b in u if a < 2} <= {w for g in l for w in g}:
                    continue
                if not {a for a, b in v if b in (2, 3)} <= {w for g in r for w in g}:
                    continue
                data = l, u, ((0, 2), (1, 3)), v, r
                wires = [w for step in data for g in step for w in g]
                weight = sum(x.bit_count() for x in apply(9, data) + dual(9, data))
                ranked.append((-min(wires.count(w) for w in range(9)), -weight, layers))
    for index, (_, _, layers) in enumerate(sorted(ranked)[:100], 1):
        yield f"repair-{index}", layers


def spread(eight):
    u = ((0, 4), (1, 5), (6, 7))
    pool = []
    for a, b, c, d, idle in permutations(range(4, 9)):
        if a == 4 or b == 5 or idle == 8:
            continue
        v = ((a, 2), (b, 3), (c, d))
        best = []
        for x, y in product((6, 7), (c, d)):
            if len({8, idle, x, y}) < 4:
                continue
            for g, h, i, j in permutations(sorted(set(range(4, 9)) - {x})):
                l = ((2, g), (3, h), (i, j))
                for t, w, z, s in permutations(sorted(set(range(4, 9)) - {y})):
                    r = ((t, 0), (w, 1), (z, s))
                    data = l, u, ((0, 2), (1, 3)), v, r
                    weight = sum(x.bit_count() for x in apply(9, data) + dual(9, data))
                    best.append((-weight, (l, u, v, r)))
        for index, item in enumerate(sorted(best)[:6]):
            pool.append((index, item))
    for index, (_, (_, layers)) in enumerate(sorted(pool)[:160], 1):
        yield f"spread-{index}", layers


def paired(depth, a, b, l, r, j):
    """Return the signed port pairs accepted by Probe.okPair at site j."""
    n = len(l)
    ports = range(-n, n + 1)

    def support(d, x, y, first, last, i, s):
        if not s or not first[abs(s) - 1]:
            return True
        k = abs(s) - 1
        if k == i:
            return False
        predicted = row(x, k, opposite(i, s))
        return any(
            row(y, k, t) == predicted
            and (d == 0 or support(d - 1, y, x, last, first, k, t))
            for t in ports
        )

    return [
        (s, t)
        for s in ports
        for t in ports
        if row(a, j, s) == row(b, j, t)
        and support(depth, a, b, l, r, j, s)
        and support(depth, b, a, r, l, j, t)
    ]


def check(n, layers):
    first, u, v, last = layers
    direct = ((0, 2), (1, 3))
    put, send = ((0, n), (1, n + 1)), ((n, 2), (n + 1, 3))
    data = first, u, direct, v, last
    word = first + put, u + send, v + put, last + send
    m, h = apply(n, data), dual(n, data)
    require(apply(n + 2, word) == m + unit(n + 2)[n:], "construction")
    replay(m, 0, data)
    replay(m, 2, word)
    out = dict(n=n, data=data, borrowed=word, rows=m, dual=h)
    if any(x == y == z for x, y, z in zip(m, h, unit(n))):
        return dict(out, status="identity")

    l = tuple(t[0] for t in expected(n, first, u))
    r = tuple(t[0] for t in expected(n, last, v))
    if not {0, 1} <= dict(u).keys() or not {2, 3} <= {y for _, y in v}:
        return dict(out, status="missing gate")
    p = [dict(u)[i] for i in range(2)]
    q = [{y: x for x, y in v}[i + 2] for i in range(2)]
    out.update(first=l, last=r, p=p, q=q)
    if not all(l[p[i]] and r[q[i]] and p[i] != i + 2 and q[i] != i for i in range(2)):
        return dict(out, status="partners")
    start, end = list(zip(unit(n), unit(n))), list(zip(m, h))
    front = back = [{s for s in range(-n, n + 1) if abs(s) != j + 1} for j in range(n)]
    rounds = []
    for _ in range(20):
        options = [list(pairs_at(start, end, j, front, back)) for j in range(n)]
        require(all((l[j], r[j]) in options[j] for j in range(n)), "outer witness")
        f = [{x for x, _ in row} for row in options]
        g = [{y for _, y in row} for row in options]
        if (front, back) == (f, g):
            break
        front, back = f, g
        rounds.append([list(map(sorted, f)), list(map(sorted, g))])
    left, right = (list(islice(matchings(d), 1001)) for d in (front, back))
    out.update(matchings=[len(left), len(right)], steps=len(rounds))
    if max(len(left), len(right)) > 1000 or len(left) * len(right) > 5000:
        return dict(out, status="budget")
    lt = [(s, board(start, s)) for s in left]
    rt = [(t, board(end, t)) for t in right]
    keep = [(s, t, a[0], b[0]) for (s, a), (t, b) in product(lt, rt) if meet(a, b)]
    require(any((s, t) == (l, r) for s, t, _, _ in keep), "meet witness")
    want = [(-p[i] - 1, -i - 3) for i in range(2)] + [
        (i + 1, q[i] + 1) for i in range(2)
    ]
    out.update(meet=len(keep), trials=[])
    for depth in (0, 1):
        alive = [
            (s, t)
            for s, t, a, b in keep
            if all(paired(depth, a, b, s, t, j) for j in range(n))
        ]
        require((l, r) in alive, "inner witness")
        a, b = board(start, l)[0], board(end, r)[0]
        ports = [paired(depth, a, b, l, r, j) for j in range(4)]
        require(all(w in opts for w, opts in zip(want, ports)), "path witness")
        alt = next((pair for pair in alive if pair != (l, r)), None)
        out["trials"].append(dict(depth=depth, outer=len(alive), ports=ports, alt=alt))
        if len(alive) == 1 and ports == [[w] for w in want]:
            return dict(out, status="candidate", depth=depth, rounds=rounds)
    return dict(out, status="ambiguous")


if __name__ == "__main__":
    data = next(data for n, data, _ in witnesses() if n == 8)
    eight = data[:2] + data[3:]
    for size, status in ((8, "candidate"), (9, "identity")):
        result = check(size, eight)
        report(case="control", **result)
        require(result["status"] == status, "control", size)
    search = (
        {"extra": extra, "repair": repair, "spread": spread}[sys.argv[1]]
        if len(sys.argv) > 1
        else cases
    )
    for name, candidate in search(eight):
        result = check(9, candidate)
        report(case=name, **result)
        if result["status"] == "candidate":
            break
