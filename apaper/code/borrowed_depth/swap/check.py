"""Enumerate original five-slot words, keeping every two-layer factorization.

The search joins column sets. Independent checks use full truth tables and
the complete two-wire subword poset. No Lean data or previous counts are read.
"""

from itertools import product
import json
import sys

from solve import extract, synthesize


SHARDS = 16


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def emit(**fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)


def matchings(sites):
    if not sites:
        yield ()
        return
    i, *rest = sites
    yield from matchings(rest)
    for index, j in enumerate(rest):
        for tail in matchings(rest[:index] + rest[index + 1 :]):
            yield ((i, j),) + tail
            yield ((j, i),) + tail


def apply(word, value):
    for layer in word:
        for i, j in layer:
            value ^= ((value >> i) & 1) << j
    return value


def truth(p):
    return bytes(
        sum(((v >> j) & 1) << i for i, j in enumerate(p)) for v in range(1 << len(p))
    )


def mask(n, word):
    return sum(
        1 << ((t * n + i) * n + j) for t, layer in enumerate(word) for i, j in layer
    )


def moves(n):
    result = {}
    for layer in matchings(list(range(n))):
        ends = [w for pair in layer for w in pair]
        require(len(set(ends)) == len(ends) and layer not in result, n, layer)
        table = bytes(apply((layer,), x) for x in range(256))
        require(table.translate(table) == bytes(range(256)), n, layer)
        result[layer] = table
    a, b = 1, 1
    for i in range(2, n + 1):
        a, b = b, b + 2 * (i - 1) * a
    require(len(result) == b == len(set(result.values())), n)
    return result


def boundary(label, p, allowed, word):
    n = len(p)
    tables = [t for layer, t in moves(n).items() if allowed.issuperset(layer)]
    goal = truth(p)
    reachable = {bytes(range(1 << n))}
    counts = [len(reachable)]
    first = None
    for d in range(1, 7):
        reachable = {x.translate(t) for x in reachable for t in tables}
        counts.append(len(reachable))
        if first is None and goal in reachable:
            first = d
    if word is None:
        require(first is None and counts[-1] == counts[-2], label)
    else:
        require(first == len(word) == 6, label, first)
        for layer in word:
            require(allowed.issuperset(layer) and layer in moves(n), layer)
        require(bytes(apply(word, v) for v in range(1 << n)) == goal, label)
    emit(
        boundary=label,
        p=p,
        layers=len(tables),
        reachable=counts,
        first=first,
        word=word,
    )


def controls():
    f, r = (0, 1), (1, 0)
    swap = (1, 0)
    good = ((f,), (r,), (f,))
    require(extract((), ()).layers == (), "empty")
    require(synthesize([0, 1], [[], [f]]) == (((), ()), 0, 1), "fixed")
    require(extract(swap, good) == (good, 3, 1), "swap")
    require(synthesize((1, 2, 0), [list(layer) for layer in good]) is None, "cycle")
    two = (((0, 1), (3, 2)), ((2, 3),), ((1, 0),), ((3, 2),), ((0, 1),))
    require(extract((1, 0, 3, 2, 4), two) == (two, 6, 1), two)
    require(bytes(apply(two, v) for v in range(32)) == truth((1, 0, 3, 2, 4)), two)
    for before in (0, 1, 2):
        short = ((),) * before + good
        require(extract(swap, short).layers == short, short)

    class Alias(type):
        def __eq__(cls, other):
            return True

    class Fake(list, metaclass=Alias):
        pass

    bad = [
        (synthesize, p, (), None)
        for p in (None, "10", (0, 0), (False, 1), (1, -1), (0, 2), Fake(swap))
    ]
    bad += [
        (synthesize, swap, slots, None)
        for slots in (
            None,
            Fake(good),
            (Fake((f,)),),
            ((Fake(f),),),
            ((),) * 6,
            (1,),
            ((1,),),
            (((0,),),),
            ((f, f),),
            (((1, 1),),),
            (((0, 2),),),
            (((-1, 0),),),
            (((False, 1),),),
        )
    ]
    bad += [
        (synthesize, swap, ((f,),), prices)
        for prices in ([], [[]], [2], [[True]], [[-1]], [[0.5]], [Fake([1])])
    ]
    bad += [
        (extract, (0, 1, 2), (layer,), None)
        for layer in ((f, r), (f, (0, 2)), (f, (2, 1)), (f, (1, 2)))
    ]
    bad += [
        (extract, swap, (), None),
        (extract, (1, 0, 2), good + (((0, 2),),), None),
        (extract, swap, good + good, None),
    ]
    rejected = 0
    for fn, p, slots, prices in bad:
        try:
            fn(p, slots, prices=prices)
        except ValueError:
            rejected += 1
            continue
        raise ValueError(("invalid input accepted", fn, p, slots, prices))

    double = ((f,), (f,))
    fixed = truth((0, 1))
    tests = [double, ((), (f,)), ((f,), ()), ((), ())]
    ok = [bytes(apply(w, x) for x in range(4)) == fixed for w in tests]
    require(ok == [True, False, False, True], ok)
    require(extract((0, 1), double) == (tests[-1], 0, 1), "greedy")
    yes, no = (f, r, f, r, r), (f, f, r, r, r)
    temporal = [
        synthesize(swap, tuple((g,) for g in order)) is not None for order in (yes, no)
    ]
    require(temporal == [True, False], temporal)
    # A zero-cost solution can be selected even when the first triple costs more.
    full = ((f, r),) * 5
    priced = synthesize(swap, full, prices=((3, 3), (3, 3), (1, 0), (0, 1), (1, 0)))
    require(priced == (((), (), (r,), (f,), (r,)), 0, 20), priced)
    emit(rejected=rejected, greedy=ok, temporal=temporal, priced=priced, two=two)

    square = tuple(
        layer
        for g in (((0, 2), (1, 3)), ((0, 3), (1, 2)))
        for layer in (g, tuple((j, i) for i, j in g), g)
    )
    links = {(i, j) for i in range(4) for j in range(4) if i // 2 != j // 2}
    boundary("square", (1, 0, 3, 2), links, square)
    triangle = ((f,), ((1, 2),), ((2, 0),), ((1, 2),), ((2, 0),), (f,))
    boundary("triangle", (1, 0, 2), {f, (1, 2), (2, 0)}, triangle)
    boundary("pair", swap, {f}, None)
    # Serializing the same gates gives the correct permutation in each case.
    # The matching check must reject the parallel word on its own.
    conflicts = [(swap, ((f, r), (f,)))]
    for layer in ((f, (0, 2)), (f, (2, 1)), (f, (1, 2))):
        conflicts.append(((0, 1, 2), (layer, layer[::-1])))
    lengths = []
    for p, word in conflicts:
        serial = tuple((g,) for layer in word for g in layer)
        require(bytes(apply(serial, x) for x in range(1 << len(p))) == truth(p), word)
        extract(p, serial)
        try:
            extract(p, word)
        except ValueError as exc:
            require(str(exc) == "actual gates must form a matching", word, exc)
        else:
            raise ValueError(("layer conflict accepted", word))
        lengths.append(len(serial))
    emit(serial_lengths=lengths, matching_rejections=len(conflicts))


def local_counts(n, i, j):
    """Brute-force all two-wire subwords. Do not presume length or direction."""
    patterns = []
    hits = []
    for z in product(((), ((0, 1),), ((1, 0),)), repeat=5):
        w = tuple(tuple((i, j) if a == 0 else (j, i) for a, b in s) for s in z)
        bits = mask(n, w)
        patterns.append(bits)
        if bytes(apply(z, x) for x in range(4)) == truth((1, 0)):
            hits.append(bits)
    minimal = [x for x in hits if not any(y != x and y & x == y for y in hits)]
    require(len(minimal) == 20 and all(x.bit_count() == 3 for x in minimal), i, j)
    both = mask(n, (((i, j), (j, i)),) * 5)
    return both, {z: sum(x & z == x for x in minimal) for z in patterns}


def replay(n, word, tables):
    values = bytes(range(1 << n))
    for layer in word:
        values = values.translate(tables[layer])
    return values


def verify(p, actual, word, answer, tables, target, selectors):
    """Check directions, times, fixed points and every input of the subword."""
    n = len(p)
    require(len(answer.layers) == len(word) == 5, p, word, answer)
    count = 1
    full = 0
    for bits, lookup in selectors:
        pair = actual & bits
        count *= lookup[pair]
        visits = pair.bit_count()
        require(visits in (3, 5), p, word, pair)
        full += visits == 5
    require(count == 3**full, p, word, count, full)
    require(answer.minimal_count == count > 0, p, word, count)
    seen = {}
    for t, layer in enumerate(answer.layers):
        # The solver orders pairs by the smaller endpoint, as does matchings().
        require(layer in tables, p, layer)
        for i, j in layer:
            require((i, j) in word[t] and p[i] == j != i, p, word, answer)
            seen.setdefault(min(i, j), []).append(i)
    require(len(seen) == len(selectors), p, word, seen)
    for pair, seq in seen.items():
        require(len(seq) == 3 and seq[0] == seq[2] != seq[1], pair, seq)
    require(answer.cost == 3 * len(seen), p, answer)
    require(replay(n, answer.layers, tables) == target, p, word, answer)


def search(n, shard=0, parts=1):
    tables = moves(n)
    unit = bytes(1 << i for i in range(n))
    halves = {}
    for a, source in tables.items():
        for b, dest in tables.items():
            x = unit.translate(source).translate(dest)
            halves.setdefault(x, []).append((a, b))
    require(sum(map(len, halves.values())) == len(tables) ** 2, n)
    index = {}
    for y, decompositions in halves.items():
        require(len(set(y)) == n and len(set(decompositions)) == len(decompositions), y)
        index.setdefault(bytes(sorted(y)), []).append(y)

    local = {(i, j): local_counts(n, i, j) for i in range(n) for j in range(i + 1, n)}
    groups = {}
    saved = {}
    tested = joined = words = 0
    for serial, (x, left) in enumerate(halves.items()):
        if serial % parts != shard:
            continue
        for c, table in tables.items():
            tested += 1
            z = x.translate(table)
            for y in index.get(bytes(sorted(z)), ()):
                joined += 1
                p = tuple(z.index(col) for col in y)
                if p not in groups:
                    require(all(p[j] == i for i, j in enumerate(p)), p, x, c, y)
                    selectors = [local[i, j] for i, j in enumerate(p) if i < j]
                    groups[p] = (truth(p), selectors, {})
                goal, selectors, hist = groups[p]
                for (a, b), (d, e) in product(left, halves[y]):
                    word = a, b, c, e, d
                    require(replay(n, word, tables) == goal, p, word)
                    actual = mask(n, word)
                    answer = extract(p, word)
                    verify(p, actual, word, answer, tables, goal, selectors)
                    key = (actual.bit_count(), answer.minimal_count)
                    hist[key] = hist.get(key, 0) + 1
                    words += 1
                    if n <= 4:
                        require(actual not in saved, n, actual)
                        saved[actual] = (p, answer.minimal_count)
    emit(
        width=n,
        shard=shard,
        parts=parts,
        layers=len(tables),
        two=len(halves),
        ordered=len(tables) ** 2,
        column_sets=len(index),
        tested=tested,
        joined=joined,
        words=words,
        inputs=words << n,
        targets=[
            [p, [[g, k, cnt] for (g, k), cnt in sorted(hist.items())]]
            for p, (_, _, hist) in sorted(groups.items())
        ],
    )
    return saved


if __name__ == "__main__":
    if sys.argv[1:] == ["controls"]:
        controls()
    elif sys.argv[1:] == ["five"]:
        search(5)
    elif len(sys.argv) == 3 and sys.argv[1] == "six":
        part = int(sys.argv[2])
        require(0 <= part < SHARDS, part)
        search(6, part, SHARDS)
    else:
        raise SystemExit("usage: check.py controls | five | six SHARD")
