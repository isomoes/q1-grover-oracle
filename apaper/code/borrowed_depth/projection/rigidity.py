"""Check every shortest word implicitly via the shortest-path DAG."""

from collections import Counter
import json
from pathlib import Path

from bounds import certificate, lower_bound
from check import distances, emit, transpose, unit


def edge(i, j, n):
    return 1 << (min(i, j) * n + max(i, j))


def shortest(n):
    # A key lists outputs on the n one-hot inputs, i.e. *columns*.
    start = unit(n)
    paths = {start: (0, 1, 0)}
    todo = [start]
    for columns in todo:
        depth, count, used = paths[columns]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                nxt = tuple(x ^ (((x >> i) & 1) << j) for x in columns)
                if nxt not in paths:
                    paths[nxt] = (depth + 1, 0, 0)
                    todo.append(nxt)
                dist, num, edges = paths[nxt]
                if dist == depth + 1:
                    paths[nxt] = (dist, num + count, edges | used | edge(i, j, n))
    return paths


def cross(rows):
    n = len(rows)
    classes = list(range(n))
    for i, row in enumerate(rows):
        for j in range(n):
            if row >> j & 1:
                classes = [classes[i] if t == classes[j] else t for t in classes]
    cut = sum(
        edge(i, j, n) for i in range(n) for j in range(i) if classes[i] != classes[j]
    )
    return len(set(classes)), cut


def inverse(rows):
    n = len(rows)
    left, right = list(rows), list(unit(n))
    for j in range(n):
        pivot = next(i for i in range(j, n) if (left[i] >> j) & 1)
        for side in (left, right):
            side[j], side[pivot] = side[pivot], side[j]
        for i in range(n):
            if i != j and (left[i] >> j) & 1:
                left[i] ^= left[j]
                right[i] ^= right[j]
    assert tuple(left) == unit(n)
    return tuple(right)


def census(n, expected):
    paths, dist = shortest(n), distances(n)
    assert len(paths) == len(dist) == expected
    best = {m: max(lower_bound(m, mask) for mask in range(1 << n)) for m in dist}
    groups = Counter()
    for cols, (d, count, used) in paths.items():
        m = transpose(cols)
        assert count > 0 and d == dist[m]
        inv = inverse(m)
        variants = m, inv, cols, transpose(inv)
        parts, cut = cross(m)
        assert all(dist[t] == d and cross(t) == (parts, cut) for t in variants)
        bound = max(best[t] for t in variants)
        assert bound <= d
        if d == bound:
            assert not used & cut, (m, d, used, cut)
            groups["tight"] += 1
            groups["words"] += count
            if parts > 1:
                groups["split"] += 1
                groups["split_words"] += count
                groups["nonempty_split"] += d > 0
        elif used & cut:
            groups["loose_cross"] += 1
        groups["total"] += 1
    emit(n=n, **groups)


def controls():
    assert shortest(2)[(2, 1)] == (3, 2, edge(0, 1, 2))
    assert cross((1, 3, 4)) == (2, edge(0, 2, 3) | edge(1, 2, 3))
    assert cross((1, 3, 4, 12))[0] == 2
    # A word returning to the identity may use a crossing twice.
    state = list(unit(3))
    edges = 0
    for i, j in ((0, 2), (0, 2)):
        state[j] ^= state[i]
        edges |= edge(i, j, 3)
    assert tuple(state) == unit(3)
    assert edges & cross(state)[1] and not shortest(3)[tuple(state)][2]
    emit(cancelled=edges, shortest=0, swap_words=2)


def compare():
    path = Path(
        "apaper/result/2026-12-18-borrowed-projection/attempt-01/workspace/stdout"
    )
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    matched = []
    for record in rows:
        if "target" not in record:
            continue
        name = record["target"]
        data = tuple(record["rows"])
        inv = inverse(data)
        for kind, m in zip(
            ("forward", "inverse", "transpose", "dual"),
            (data, inv, transpose(data), transpose(inv)),
            strict=True,
        ):
            result = record["bounds"][kind]
            q, r = certificate(m, result["columns"])
            assert (len(q), sorted(r)) == (result["q"], result["tags"])
            assert len(q) + len(r) == result["lower"]
        matched.append(name)
        if name.isdigit():
            assert record["lower"] == 11 and record["upper"] == 12
            emit(part=name, lower=11, upper=12)
            continue
        n = len(data)
        dual = transpose(inv)
        larger = next(x for x in rows if x.get("base") == n)
        assert tuple(larger["dual"]) == dual
        choices = (
            ((14, [6, 10, 12]), (174, [12, 38, 42]))
            if n == 8
            else ((270, [6, 10, 12, 260]), (302, [12, 38, 42, 292]))
        )
        assert record["bounds"]["dual"]["columns"] == choices[0][0]
        assert larger["columns"] == choices[1][0]
        for mask, labels in choices:
            q, r = certificate(dual, mask)
            assert q == set(range(8)) and r == set(labels)
            assert record["lower"] == record["upper"] == len(q) + len(r)
            emit(n=n, mask=mask, projected=[t & mask for t in dual], labels=labels)
    assert matched == [
        "fourteen/both.out",
        "nine_data/first/raw.out",
        "09",
        "18",
        "21",
        "23",
        "25",
    ]


if __name__ == "__main__":
    controls()
    for width, size in enumerate((1, 1, 6, 168, 20160)):
        census(width, size)
    compare()
    emit(completed=True)
