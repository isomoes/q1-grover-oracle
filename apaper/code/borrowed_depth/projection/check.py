"""Finite conformance and failure controls for the unrestricted gate bound."""

from collections import Counter, deque
import json
from pathlib import Path
import sys

from bounds import certificate, lower_bound

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tradeoff"))
from family import first_budget, optimum, schedule

if not __debug__:
    raise RuntimeError("enable assertions")

SOURCE = Path("apaper/result/2026-12-18-borrowed-tradeoff")


def emit(**values):
    print(json.dumps(values, sort_keys=True, separators=(",", ":")), flush=True)


def unit(n):
    return tuple(1 << i for i in range(n))


def transpose(m):
    return tuple(sum((1 << j) for j, x in enumerate(m) if x & u) for u in unit(len(m)))


def effect(m, x):
    return sum(((z & x).bit_count() % 2) << i for i, z in enumerate(m))


def replay(n, word, *, reverse=False, flip=False):
    rows = list(unit(n))
    for layer in word[::-1] if reverse else word:
        free = set(range(n))
        for a, b in layer:
            assert type(a) is type(b) is int
            free.remove(a)
            free.remove(b)
            c, t = (b, a) if flip else (a, b)
            rows[t] ^= rows[c]
    return tuple(rows)


def verify(m, word, cost, full=True):
    n = len(m)
    assert sum(map(len, word)) == cost and replay(n, word) == m
    tests = range(1 << n) if full else unit(n)
    for x in tests:
        y = x
        for layer in word:
            for c, t in layer:
                y ^= (y >> c & 1) << t
        assert y == effect(m, x)
    return len(tests)


def best(m):
    n = len(m)
    candidates = []
    for mask in range(1 << n):
        changed, tags = certificate(m, mask)
        # Compute projections independently from single-column probes.
        probes = [1 << i for i in range(n) if mask >> i & 1]
        images = [effect(m, z) for z in probes]
        labels = [sum(x for x, y in zip(probes, images) if y & i) for i in unit(n)]
        valid = set()
        for val in labels:
            if val.bit_count() > 1 and all(
                not (mask >> j & 1) for j, z in enumerate(labels) if z == val
            ):
                valid.add(val)
        assert tags == valid and changed == {i for i, z in enumerate(m) if z != 1 << i}
        candidates.append((len(changed) + len(tags), -mask, sorted(tags)))
    lower, negative, tags = max(candidates)
    return dict(
        lower=lower, columns=-negative, q=lower - len(tags), r=len(tags), tags=tags
    )


def distances(n):
    identity = unit(n)
    cost = {identity: 0}
    todo = deque([identity])
    while todo:
        m = todo.popleft()
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                a = m[:i] + (m[i] ^ m[j],) + m[i + 1 :]
                if a not in cost:
                    cost[a] = cost[m] + 1
                    todo.append(a)
    return cost


def controls():
    # Initial tags, retained-coordinate outputs and duplicate values are free
    # or counted once. Dropping any of these rules can overestimate the cost.
    for n, count in enumerate((1, 1, 6, 168, 20160)):
        dist = distances(n)
        assert len(dist) == count
        gaps = Counter()
        for m, cost in dist.items():
            bound = max(lower_bound(m, mask) for mask in range(1 << n))
            assert bound <= cost
            gaps[cost - bound] += 1
        emit(control=n, total=count, masks=count << n, slack=sorted(gaps.items()))
        if n == 2:
            assert dist[(1, 3)] == 1 == lower_bound((1, 3), 1)
        if n == 3:
            # c0 -> c1 followed by c1 -> c2. Tag 3 is already needed at c1.
            assert dist[(1, 3, 7)] == 2 == lower_bound((1, 3, 7), 3)
        if n == 4:
            # Add the old and new values of line 2 to line 3.
            assert dist[(1, 2, 7, 11)] == 4
            assert certificate((1, 2, 7, 11), 3)[1] == {3}
    repeated = (1, 2, 7, 11, 19)
    reuse = [[(0, 1)], [(1, 2)], [(1, 3)], [(1, 4)], [(0, 1)]]
    assert verify(repeated, reuse, 5) == 32 and lower_bound(repeated, 3) == 4
    assert 3 + 3 > 5  # Incorrectly counting three copies as distinct.
    for bad in (([0], 0), ([2], 0), ([1], 2), ([True], 0), ([1], -1), ([], True)):
        try:
            certificate(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    assert [first_budget(x) for x in (0, 7, 8, 9)] == [None, None, 14, 15]
    for bad in ((7, 1, 1, 4), (8, -1, 0, 4), (9, 1, True, 4), (8, 1, 1, -1)):
        try:
            schedule(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    emit(invalid=10, repeated=repeated, reuse=reuse, shared=[1, 3, 7], initial=[1, 3])


def oriented(m, word):
    inverse = replay(len(m), word, reverse=True)
    assert all(effect(inverse, effect(m, x)) == x for x in unit(len(m)))
    dual = replay(len(m), word, flip=True)
    assert transpose(dual) == inverse
    assert transpose(m) == replay(len(m), word, flip=True, reverse=True)
    return dict(forward=m, inverse=inverse, transpose=transpose(m), dual=dual)


def target(label, pure, extra):
    m = tuple(pure["rows"])
    n = len(m)
    assert tuple(extra["rows"]) == m + (1 << n,)
    base = pure["optimal"][0]
    borrowed = extra["optimal"][0]
    total = verify(m, base, pure["minimum"])
    total += verify(m + (1 << n,), borrowed, extra["minimum"])
    # On these seven inputs the relay has the forward orientation.
    endpoints = [tuple(g) for layer in borrowed for g in layer if n in g]
    assert endpoints == [(0, n), (n, 1)] * 2
    five = [[g for g in layer if n not in g] for layer in borrowed]
    five.insert(2, [(0, 1)])
    upper = extra["minimum"] - 3
    total += verify(m, five, upper)
    variants = oriented(m, base)
    bounds = {name: best(rows) for name, rows in variants.items()}
    lower = max(v["lower"] for v in bounds.values())
    assert lower <= upper
    emit(
        target=label,
        rows=m,
        inputs=total,
        bounds=bounds,
        five=five,
        lower=lower,
        upper=upper,
    )
    return m, variants["dual"], upper


def repeat(m, k, b):
    return tuple(x << (j * len(m)) for j in range(k) for x in m) + tuple(
        1 << (k * len(m) + i) for i in range(b)
    )


def family(m, dual, upper):
    base = len(m)
    mask = sum(1 << j for j in (1, 2, 3, 5, base - 1))
    tags = {38, 42, 12} | ({292} if base == 9 else set())
    assert upper == (11 if base == 8 else 12)
    assert certificate(dual, mask) == (set(range(8)), tags)
    emit(
        base=base,
        dual=dual,
        columns=mask,
        projected=[x & mask for x in dual],
        tags=sorted(tags),
    )
    for pairs in range(4):
        n = base + 2 * pairs
        padded = m + tuple(x << j for j in range(base, n, 2) for x in (1, 3))
        other = dual + tuple(x << j for j in range(base, n, 2) for x in (3, 2))
        columns = mask
        for k in range(5):
            for b in (0, 1, 3):
                rows = repeat(padded, k, b)
                projected = repeat(other, k, b)
                merged = sum(columns << (n * i) for i in range(k))
                lower = lower_bound(projected, merged)
                assert lower == k * (upper + pairs)
                result, tested = [], 0
                for d in (0, 3, 4, 5, 6, 100):
                    expected = (
                        0
                        if not k
                        else None
                        if d < 4
                        else k * (upper + pairs + 4) - min(k, b)
                        if d == 4
                        else lower
                    )
                    assert optimum(n, k, b, d) == expected
                    word = schedule(n, k, b, d)
                    if expected is None:
                        assert word is None
                    else:
                        assert len(word) <= d
                        tested += verify(rows, word, expected, full=False)
                        assert replay(len(rows), word, flip=True) == projected
                        if d >= 5:
                            assert all(max(g) < n * k for l in word for g in l)
                    result.append(expected)
                emit(
                    n=n,
                    copies=k,
                    b=b,
                    gates=result,
                    unrestricted=lower,
                    columns_tested=tested,
                )


def load(path):
    return [json.loads(line) for line in (SOURCE / path).read_text().splitlines()[-2:]]


if __name__ == "__main__":
    controls()
    for path in ("fourteen/both.out", "nine_data/first/raw.out"):
        family(*target(path, *load(path)))
    for part in ("09", "18", "21", "23", "25"):
        target(part, *load(f"independent/attempt-01/logs/{part}.out"))
    for name, m, word in (
        (
            "first5",
            (22, 5, 6, 23, 24),
            [
                [(1, 2), (3, 4)],
                [(0, 3), (2, 4)],
                [(0, 1)],
                [(2, 1), (4, 3)],
                [(3, 0), (2, 4)],
            ],
        ),
        (
            "orbit7",
            (12, 31, 26, 28, 24),
            [
                [(0, 2), (3, 4)],
                [(2, 1), (3, 0)],
                [(4, 1)],
                [(2, 0), (4, 3)],
                [(0, 3), (1, 2)],
            ],
        ),
    ):
        tests = verify(m, word, 9)
        emit(
            comparison=name,
            rows=m,
            inputs=tests,
            bounds={label: best(w) for label, w in oriented(m, word).items()},
        )
    emit(completed=True)
