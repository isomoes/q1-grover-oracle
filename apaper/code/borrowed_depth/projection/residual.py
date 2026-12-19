"""Peel one final CNOT at a time, lower-bounding the remaining action afresh."""

from itertools import combinations, permutations
import json
from pathlib import Path

from bounds import lower_bound


if not __debug__:
    raise RuntimeError("enable assertions")

SOURCE = Path(
    "apaper/result/2026-12-18-borrowed-projection/attempt-01/workspace/stdout"
)


def emit(**fields):
    print(json.dumps(fields, separators=(",", ":"), sort_keys=True), flush=True)


def basis(n):
    return tuple(1 << i for i in range(n))


def apply(rows, i, j):
    return rows[:j] + (rows[i] ^ rows[j],) + rows[j + 1 :]


def replay(n, word):
    rows = basis(n)
    for i, j in word:
        assert 0 <= i < n and 0 <= j < n and i != j
        rows = apply(rows, i, j)
    return rows


def transpose(rows):
    return tuple(
        sum(1 << i for i, v in enumerate(rows) if v & b) for b in basis(len(rows))
    )


def inv(rows):
    a = list(rows)
    b = list(basis(len(rows)))
    for i, bit in enumerate(basis(len(rows))):
        j = next(k for k in range(i, len(rows)) if a[k] & bit)
        for array in (a, b):
            array[i], array[j] = array[j], array[i]
        for j in range(len(rows)):
            if j != i and a[j] & bit:
                a[j] ^= a[i]
                b[j] ^= b[i]
    assert tuple(a) == basis(len(rows))
    return tuple(b)


def orientations(rows, dual):
    return rows, dual, transpose(dual), transpose(rows)


def filters(rows, dual):
    """Skip masks whose complementary positions or available labels are too few."""
    n = len(rows)
    original = orientations(rows, dual)
    order = sorted(
        range(1 << n),
        key=lambda m: (
            -max(lower_bound(matrix, m) for matrix in original),
            m.bit_count(),
            m,
        ),
    )
    options = {}
    for need in range(1, n + 2):
        choices = []
        for mask in order:
            size = mask.bit_count()
            if min(n - size, (1 << size) - size - 1) < need:
                continue
            keep = tuple(i for i in range(n) if mask >> i & 1)
            rest = tuple(i for i in range(n) if i not in keep)
            choices.append((mask, keep, rest))
        options[need] = choices
    return options


def excluded(rows, dual, limit, masks):
    unit = basis(len(rows))
    q = sum(v != e for v, e in zip(rows, unit))
    p = sum(v != e for v, e in zip(dual, unit))
    if max(q, p) > limit:
        return "rows"
    forms = orientations(rows, dual)
    for index in (0, 2, 1, 3) if q >= p else (1, 3, 0, 2):
        form = forms[index]
        need = limit + 1 - (p if index % 2 else q)
        for mask, keep, rest in masks.get(need, ()):
            tags = {form[j] & mask for j in rest}
            if len(tags) < need:
                continue
            for j in keep:
                tags.discard(form[j] & mask)
            if sum(t.bit_count() > 1 for t in tags) >= need:
                return ("forward", "dual", "inverse", "transpose")[index]
    return None


def solve(rows, cap):
    n = len(rows)
    identity = basis(n)
    dual = transpose(inv(rows))
    masks = filters(rows, dual)
    if excluded(rows, dual, cap, masks):
        return None, []
    active = {rows: (dual, ())}
    expanded = edges = 0
    counts = []
    for fuel in range(cap, -1, -1):
        if identity in active:
            word = active[identity][1]
            assert replay(n, word) == rows and len(word) <= cap
            return word, counts
        if not active or fuel == 0:
            break
        expanded += len(active)
        edges += len(active) * n * (n - 1)
        if expanded > 10000 or edges > 560000:
            raise RuntimeError((fuel, expanded, edges, "inconclusive"))
        pending, rejected, stats = {}, set(), {}
        for current, (other, tail) in active.items():
            assert transpose(inv(current)) == other
            for gate in permutations(range(n), 2):
                i, j = gate
                new = apply(current, i, j)
                if new in pending or new in rejected:
                    key = "repeat"
                else:
                    nxt = apply(other, j, i)
                    key = excluded(new, nxt, fuel - 1, masks)
                    if key is None:
                        pending[new] = (nxt, (gate,) + tail)
                        if len(pending) > 10000:
                            raise RuntimeError((fuel, len(pending), "inconclusive"))
                        key = "kept"
                    else:
                        rejected.add(new)
                stats[key] = stats.get(key, 0) + 1
        num = len(active) * n * (n - 1)
        assert sum(stats.values()) == num
        counts.append(dict(fuel=fuel, states=len(active), edges=num, result=stats))
        active = pending
    return None, counts


def controls():
    for n, size in enumerate((1, 1, 6, 168)):
        # Reference: propagate columns on one-hot inputs without row addition.
        todo = [basis(n)]
        distance = {todo[0]: 0}
        for cols in todo:
            for pair in combinations(range(n), 2):
                for c, t in (pair, pair[::-1]):
                    other = tuple(b ^ ((b >> c & 1) << t) for b in cols)
                    if other not in distance:
                        distance[other] = distance[cols] + 1
                        todo.append(other)
        assert len(distance) == size
        for cols, d in distance.items():
            rows = transpose(cols)
            word, _ = solve(rows, d)
            assert word is not None and len(word) == d
            if d:
                assert solve(rows, d - 1)[0] is None
        emit(control=n, maps=size, cheaper=size - 1)


if __name__ == "__main__":
    controls()
    targets = {
        r["target"]: r
        for r in map(json.loads, SOURCE.read_text().splitlines())
        if "target" in r
    }
    for label in ("fourteen/both.out", "18", "09", "21", "23", "25"):
        target = targets[label]
        rows = tuple(target["rows"])
        reference = sum(target["five"], [])
        assert target["lower"] == 11 and target["upper"] == len(reference)
        assert len(rows) == 8 and replay(8, reference) == rows
        word, stats = solve(rows, 11)
        if label == "fourteen/both.out":
            assert word is not None
        else:
            assert len(reference) == 12
        emit(
            label=label,
            word=word,
            minimum=len(reference if word is None else word),
            expanded=sum(layer["states"] for layer in stats),
            layers=stats,
        )
    emit(completed=True)
