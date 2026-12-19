"""Finite tests of the blockwise projection surplus, including nonminimal words."""

from collections import Counter
from itertools import permutations, product
import json


if not __debug__:
    raise RuntimeError("enable assertions")


def emit(**data):
    print(json.dumps(data, separators=(",", ":"), sort_keys=True), flush=True)


def unit(n):
    return tuple(1 << i for i in range(n))


def run(n, word):
    rows = list(unit(n))
    for i, j in word:
        assert 0 <= i < n and 0 <= j < n and i != j
        rows[j] ^= rows[i]
    return tuple(rows)


def singles(n):
    """The independent distance search propagates output columns."""
    order = [unit(n)]
    words = {order[0]: ()}
    for cols in order:
        for c, t in permutations(range(n), 2):
            nxt = tuple(x ^ ((x >> c & 1) << t) for x in cols)
            if nxt not in words:
                words[nxt] = words[cols] + ((c, t),)
                order.append(nxt)
    out = {}
    for cols, word in words.items():
        m = tuple(
            sum(((x >> i) & 1) << j for j, x in enumerate(cols)) for i in range(n)
        )
        assert run(n, word) == m
        q = sum(x != 1 << i for i, x in enumerate(m))
        scores = []
        for mask in range(1 << n):
            projected = [x & mask for x in m]
            new = set(projected) - set(unit(n)) - {0}
            for i, value in enumerate(projected):
                if mask >> i & 1:
                    new.discard(value)
            scores.append((q + len(new), mask, new))
        assert all(val <= len(word) for val, _, _ in scores)
        best = max(scores, key=lambda z: z[0])
        out[m] = word, (best, scores[0], scores[-1])
    assert len(out) == (1, 1, 6, 168)[n]
    return out


def specifications(parts, tables):
    """Map direct sums to the restrictions, exact costs, and certificates."""
    blocks = tuple(i for i, size in enumerate(parts) for _ in range(size))
    out = {}
    for combo in product(*(tables[k].items() for k in parts)):
        rows, word, price, levels = [], [], [], [[], [], []]
        masks, tags = [0] * 3, [set(), set(), set()]
        for m, (short, checks) in combo:
            off = len(rows)
            rows.extend(x << off for x in m)
            word.extend((i + off, j + off) for i, j in short)
            price.append(len(short))
            for k, (lower, mask, labels) in enumerate(checks):
                levels[k].append(lower)
                masks[k] |= mask << off
                tags[k].update(x << off for x in labels)
        out[tuple(rows)] = blocks, price, tuple(zip(levels, masks, tags)), tuple(word)
    return out


def merge(groups, i, j):
    a, b = groups[i], groups[j]
    if a == b:
        return False
    groups[:] = [a if g == b else g for g in groups]
    return True


def first(x):
    assert x
    return (x & -x).bit_length() - 1


def components(word, blocks, k):
    reach = list(unit(k))
    touched = set()
    for i, j in word:
        a, b = blocks[i], blocks[j]
        if a != b:
            reach[a] |= 1 << b
            touched.update((a, b))
    for j in range(k):
        for i in range(k):
            if reach[i] >> j & 1:
                reach[i] |= reach[j]
    # Two vertices are mutually reachable iff their reflexive reach sets agree.
    group = [reach.index(x) for x in reach]
    nontrivial = {i for i in range(k) if group.count(group[i]) > 1}
    return group, touched, nontrivial


def inequalities(word, rows, spec, stats):
    blocks, price, checks, _ = spec
    lower, _, _ = checks[0]
    k = len(price)
    group, touched, nontrivial = components(word, blocks, k)
    active = {i for i in range(k) if price[i] > lower[i]}
    out, degrees, d = list(unit(len(rows))), [0] * k, 0
    for i, j in word:
        a, b = group[blocks[i]], group[blocks[j]]
        if a == b:
            out[j] ^= out[i]
        else:
            degrees[a] += 1
            degrees[b] += 1
            d += 1
    assert tuple(out) == rows and 1 not in degrees
    g = len(word)
    a = sum(lower) + len(active)
    b = sum(lower) + len(active | touched)
    c = d + sum(lower[i] + 1 if i in nontrivial else price[i] for i in range(k))
    assert a <= b <= c <= g, (word, rows, lower, price, group, (a, b, c, g))
    stats["eligible"] += 1
    stats["touch"] += bool(touched)
    stats["short"] += bool(active)
    stats["scc"] += bool(nontrivial)
    stats["deleted"] += bool(d)
    stats["removed_gates"] += d
    stats["brief"] += bool(g == sum(lower) + 1)
    for name, bound in zip(("one", "two", "three"), (a, b, c)):
        stats[name] += bound == g
        stats["min_" + name] = min(stats.get("min_" + name, g), g - bound)
    if touched:
        stats["tight_touch"] += b == g
        stats["cross_min"] = min(stats.get("cross_min", g), g - sum(lower))
    return d


def accounting(word, goal, spec, strategy, stats):
    """Track the three disjoint charges, mergers and maximal foreign stays."""
    block, price, checks, _ = spec
    lower, mask, labels = checks[strategy]
    k, n = len(price), len(block)
    rows = list(unit(n))
    last, enter, born, merges, moves = {}, {}, {}, set(), []
    groups = list(range(k))
    for t, (i, j) in enumerate(word):
        last[j] = t
        source, before = rows[i] & mask, rows[j] & mask
        if (
            source
            and before
            and merge(groups, block[first(source)], block[first(before)])
        ):
            merges.add(t)
        rows[j] ^= rows[i]
        after = rows[j] & mask
        if after in labels and after not in born:
            born[after] = t
            assert source and before
        if not before and after:
            enter[j] = t
            moves.append((t, j, block[first(after)]))
    assert tuple(rows) == goal and born.keys() == labels
    changed = {i for i, r in enumerate(rows) if r != 1 << i}
    reserve = {enter[i] if rows[i] & mask in labels else last[i] for i in changed}
    assert len(reserve) == len(changed) and reserve.isdisjoint(born.values())
    spare = set(range(len(word))) - reserve - set(born.values())
    assert len(spare) == len(word) - sum(lower)
    connected, storage = groups[:], set()
    for t, j, share in moves:
        if groups[block[j]] != groups[share]:
            storage.add(t)
            merge(connected, block[j], share)
    assert merges.isdisjoint(storage) and merges | storage <= spare
    for g in set(connected):
        part = {u for u, c in enumerate(connected) if c == g}
        ids = {t for t, (_, j) in enumerate(word) if block[j] in part}
        count = len(ids & spare)
        assert len(ids) == sum(lower[i] for i in part) + count
        s = len({groups[i] for i in part})
        assert len(ids & merges) == len(part) - s and len(ids & storage) >= s - 1
        if count < len(part):
            assert count == 0 and len(part) == 1
            assert not any(block[word[t][0]] not in part for t in ids)
            assert sum(price[i] for i in part) == len(ids)
    cross = next((t for t, (i, j) in enumerate(word) if block[i] != block[j]), None)
    stats["tables"] += 1
    stats["merge"] += bool(merges)
    stats["storage"] += bool(storage)
    stats["both"] += bool(merges and storage)
    stats["first_charged"] += cross is not None and cross not in spare
    stats["zero_final_change"] += any(not (rows[j] & mask) for j in changed)
    stats["labels"] += bool(labels)
    return reserve, born, spare, merges, storage


def controls(tables):
    stats, charges = Counter(), Counter()
    # The first cross-block gate is a reserved copy, not an extra gate.
    word = ((0, 3), (1, 0), (0, 3), (1, 0), (2, 3))
    rows = run(4, word)
    block, price, _, short = specifications((1, 3), tables)[rows]
    assert rows == (1, 2, 4, 14) and price == [0, 2]
    spec = block, price, [([0, 2], 7, {6})], short
    assert inequalities(word, rows, spec, stats) == 0
    reserve, born, extra, combines, stores = accounting(word, rows, spec, 0, charges)
    assert reserve == {0} and born == {6: 4} and extra == {1, 2, 3}
    assert combines == {1} and not stores and charges["first_charged"] == 1
    # An actual temporary stay, a merger and one nontrivial SCC with two
    # other singleton blocks. A downstream pair of gates must be deleted.
    word = ((0, 3), (0, 3), (0, 1), (0, 1), (1, 0), (1, 0), (1, 2), (1, 2))
    rows = run(4, word)
    assert rows == unit(4)
    spec = tuple(range(4)), [0] * 4, [([0] * 4, 3, set())], ()
    assert inequalities(word, rows, spec, stats) == 4
    _, _, _, combines, stores = accounting(word, rows, spec, 0, charges)
    assert combines == {2} and stores == {0, 6}
    assert charges["both"] == 1 and stats["scc"] == 2
    emit(controls=stats, accounting=charges)


def census(n, cap, partitions, tables):
    index = {}
    counts = {}
    for parts in partitions:
        label = "+".join(map(str, parts))
        counts[label] = Counter()
        for rows, spec in specifications(parts, tables).items():
            index.setdefault(rows, []).append((spec, counts[label]))
    rows, word = list(unit(n)), []
    gates = tuple(permutations(range(n), 2))
    sizes = [0] * (cap + 1)

    def visit(d):
        sizes[d] += 1
        key = tuple(rows)
        for spec, stats in index.get(key, ()):
            inequalities(word, key, spec, stats)
        if d < cap:
            for edge in gates:
                i, j = edge
                word.append(edge)
                rows[j] ^= rows[i]
                visit(d + 1)
                rows[j] ^= rows[i]
                word.pop()

    visit(0)
    assert sizes == [len(gates) ** d for d in range(cap + 1)]
    assert not word and tuple(rows) == unit(n)
    emit(width=n, sizes=sizes, partitions=counts)


def pairs(tables):
    stats, checks = Counter(), Counter()
    for m, (left, lc) in tables[3].items():
        for h, (right, rc) in tables[3].items():
            rows = m + tuple(x << 3 for x in h)
            word = left + tuple((i + 3, j + 3) for i, j in right)
            cases = [word, ((0, 3), (0, 3)) + word]
            if word:
                (i, j), rest = word[0], word[1:]
                aux = 3 if i < 3 else 0
                cases.append(((i, aux), (aux, j)) * 2 + rest)
            level = [
                ([a, b], p | q << 3, s | {x << 3 for x in t})
                for (a, p, s), (b, q, t) in zip(lc, rc)
            ]
            spec = (0, 0, 0, 1, 1, 1), [len(left), len(right)], level, word
            for trial in cases:
                assert run(6, trial) == rows
                inequalities(trial, rows, spec, stats)
                for k in range(3):
                    accounting(trial, rows, spec, k, checks)
    assert stats["eligible"] == 3 * 168**2 - 1
    assert checks["tables"] == 3 * stats["eligible"]
    emit(pairs=168**2, tests=stats, accounting=checks)


if __name__ == "__main__":
    tables = [singles(n) for n in range(4)]
    emit(orders=list(map(len, tables)))
    controls(tables)
    census(2, 6, [(1, 1)], tables)
    census(3, 7, [(2, 1), (1, 1, 1)], tables)
    census(4, 6, [(3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)], tables)
    pairs(tables)
    emit(completed=True)
