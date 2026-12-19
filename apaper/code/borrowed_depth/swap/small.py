"""Small-width oracle: traverse all words, subwords and graph permissions."""

from itertools import permutations, product

from check import apply, emit, mask, require, search, truth
from solve import extract, synthesize


def price(t, i, j):
    return (3 * t + 5 * i + 7 * j + 2 * i * j + 1) % 11


def weights(slots):
    return tuple(
        tuple(price(t, i, j) for i, j in layer) for t, layer in enumerate(slots)
    )


def cost(word):
    return sum(map(sum, weights(word)))


def direct(n):
    """Use ordered sources and targets, no halfway join or permutation filter."""
    targets = {truth(p): p for p in permutations(range(n))}
    layers = []
    for size in range(n // 2 + 1):
        for seq in permutations(range(n), 2 * size):
            if seq[:size] == tuple(sorted(seq[:size])):
                layers.append(tuple(zip(seq[:size], seq[size:])))
    # Compose the entire truth table for each possible time-ordered word.
    tables = {
        layer: bytes(
            x ^ sum(1 << j for i, j in layer if x & (1 << i)) for x in range(256)
        )
        for layer in layers
    }
    require(len(layers) == len(tables) == len(set(tables.values())), n)
    hits = {}
    scanned = 0
    for a, b, c, d in product(layers, repeat=4):
        values = bytes(range(1 << n))
        for step in (a, b, c, d):
            values = values.translate(tables[step])
        for e in layers:
            scanned += 1
            p = targets.get(values.translate(tables[e]))
            if p is not None:
                word = a, b, c, d, e
                key = mask(n, word)
                require(key not in hits, n, word)
                hits[key] = (p, word, cost(word))
    require(scanned == len(layers) ** 5, n)
    return scanned, hits


def subwords(n, matched):
    scanned, hits = direct(n)
    require(hits.keys() == matched.keys(), n, len(hits), len(matched))
    minimal = set()
    subsets = same = 0
    for key in sorted(hits, key=int.bit_count):
        p, word, _ = hits[key]
        sub = key
        best = None
        count = 0
        while True:
            subsets += 1
            if sub in hits and hits[sub][0] == p:
                same += 1
                value = hits[sub][2]
                best = value if best is None else min(value, best)
                if sub in minimal:
                    count += 1
            if sub == 0:
                break
            sub = (sub - 1) & key
        # Every proper subword appeared earlier, by increasing gate count.
        if not count:
            minimal.add(key)
            count = 1
        require(matched[key] == (p, count), n, word, count)
        plan = extract(p, word, prices=weights(word))
        require((plan.cost, plan.minimal_count) == (best, count), n, word, plan)
        require(len(plan.layers) == len(word) and cost(plan.layers) == best, word, plan)
        for layer, original in zip(plan.layers, word, strict=True):
            ends = [i for gate in layer for i in gate]
            require(len(ends) == len(set(ends)) and set(layer) <= set(original), plan)
        actual = bytes(apply(plan.layers, x) for x in range(1 << n))
        require(actual == truth(p), word, plan)
        chosen = mask(n, plan.layers)
        require(chosen & key == chosen and chosen in minimal, plan)
        require(hits[chosen][0] == p and hits[chosen][2] == best, plan)
    emit(
        direct=n,
        scanned=scanned,
        hits=len(hits),
        subsets=subsets,
        correct_subsets=same,
        minimal=len(minimal),
        weighted=len(hits),
    )
    return hits, minimal


def graph(n, hits, minimal, restricted, target=None):
    """Classify every permission mask by its actual successful subwords.

    In a static graph each directed edge is one bit. Temporal graphs use
    different bits per time, and all edges outside 'restricted' are free
    to appear at every time (their price is unchanged).
    """
    static = target is None
    edges = tuple(permutations(range(n), 2))
    fixed = tuple(e for e in edges if e not in restricted)
    k = len(restricted)
    bits = k if static else 5 * k
    size = 1 << bits
    choices = [
        fixed + tuple(e for i, e in enumerate(restricted) if s >> i & 1)
        for s in range(1 << k)
    ]
    flag = {
        (t, edge): 1 << (i if static else t * k + i)
        for t in range(5)
        for i, edge in enumerate(restricted)
    }
    # Every legal word here has <= 10 gates, each price <= 10.
    infinity = 101
    yes = queries = total_cost = total_minimal = 0
    cases = permutations(range(n)) if static else (target,)
    for p in cases:
        goal = truth(p)
        best, count = [infinity] * size, [0] * size
        for key, (q, word, value) in hits.items():
            if p != q:
                continue
            needed = 0
            for t, layer in enumerate(word):
                for gate in layer:
                    needed |= flag.get((t, gate), 0)
            best[needed] = min(best[needed], value)
            count[needed] += key in minimal
        # Subset transform: include a schedule in every permission superset.
        for bit in range(bits):
            step = 1 << bit
            for start in range(0, size, step * 2):
                for lo in range(start, start + step):
                    hi = lo + step
                    if best[lo] < best[hi]:
                        best[hi] = best[lo]
                    count[hi] += count[lo]
        for s, optimum in enumerate(best):
            if static:
                slots = (choices[s],) * 5
            else:
                slots = tuple(
                    choices[(s >> (k * t)) & ((1 << k) - 1)] for t in range(5)
                )
            plan = synthesize(p, slots, prices=weights(slots))
            queries += 1
            require((plan is None) == (optimum == infinity) == (count[s] == 0), p, s)
            if not static and k == 2 and n > 2:
                induced = tuple(
                    tuple(e for e in layer if max(e) < 2) for layer in slots
                )
                pair = synthesize((1, 0), induced, prices=weights(induced))
                require((pair is None) == (plan is None), n, s, pair, plan)
                if pair is not None:
                    require(pair == plan, n, s, pair, plan)
            if plan is not None:
                require(
                    plan.cost == optimum and plan.minimal_count == count[s], p, s, plan
                )
                require(
                    cost(plan.layers) == optimum and len(plan.layers) == len(slots),
                    plan,
                )
                require(mask(n, plan.layers) in minimal, plan)
                for allowed, layer in zip(slots, plan.layers, strict=True):
                    ends = [i for e in layer for i in e]
                    require(
                        len(ends) == len(set(ends)) and set(layer) <= set(allowed), plan
                    )
                actual = bytes(apply(plan.layers, x) for x in range(1 << n))
                require(actual == goal, p, plan)
                yes += 1
                total_cost += optimum
                total_minimal += count[s]
    emit(
        graph="static" if static else "temporal",
        width=n,
        target=target,
        bits=bits,
        queries=queries,
        yes=yes,
        cost=total_cost,
        minimal=total_minimal,
    )


if __name__ == "__main__":
    first = ((0, 1), (1, 0))
    for n in range(5):
        hits, minimal = subwords(n, search(n))
        graph(n, hits, minimal, tuple(permutations(range(n), 2)))
        if n >= 2:
            graph(n, hits, minimal, first, (1, 0) + tuple(range(2, n)))
        if n == 4:
            graph(n, hits, minimal, first + ((2, 3), (3, 2)), (1, 0, 3, 2))
