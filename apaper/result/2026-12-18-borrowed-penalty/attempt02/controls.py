"""Physical small-width controls, with no abstract paths in the simulator."""

import json
from collections import defaultdict
from itertools import combinations, permutations

import enumerate_pairs as ep


def matchings(n):
    for k in range(n // 2 + 1):
        for g in combinations(permutations(range(n), 2), k):
            if len({i for pair in g for i in pair}) == 2 * k:
                yield g


def step(state, g):
    result = list(state)
    for i, j in g:
        f, h = state[i]
        a, b = state[j]
        result[i], result[j] = (f, h ^ b), (a ^ f, b)
    return tuple(result)


def describe(l, u):
    paths = []
    for a, b in l:
        for c, d in u:
            if a < 2 <= b == c and d < 2:
                paths.append((a, d, 0))
            if b < 2 <= a == d and c < 2:
                paths.append((b, c, 1))
    return tuple(tuple(e for e in g if max(e) < 2) for g in (l, u)) + (
        tuple(sorted(paths)),
    )


def replay(table, n, count):
    assert sum(map(len, table)) == count
    for x in range(1 << n):
        y = x
        for g in table:
            assert len({i for pair in g for i in pair if 0 <= i < n}) == 2 * len(g)
            for i, j in g:
                y ^= (y >> i & 1) << j
        assert y == (x & 32) + sum(
            ((x & m).bit_count() % 2) << i for i, m in enumerate(ep.M)
        )


def main():
    assert __debug__
    replay(ep.FOUR, 6, 12)
    replay(ep.FIVE, 5, 9)
    start = ((1, 2), (1, 2))
    init = ((1, 1), (2, 2), (0, 0), (0, 0))
    halves = {x[0]: x for x in ep.halves(start)}
    actual = defaultdict(set)
    by_state = defaultdict(set)
    gates = list(matchings(4))
    assert len(gates) == 25
    for l in gates:
        for u in gates:
            state = step(step(init, l), u)
            key = describe(l, u)
            _, cut, cost = halves[key]
            assert cut == tuple(state[i][b] for b in range(2) for i in range(2))
            assert cost <= sum(i < 2 for g in (l, u) for edge in g for i in edge)
            actual[key].update(state[2:])
            by_state[state].add(key)
    assert actual.keys() == halves.keys()
    for desc, rows in actual.items():
        masks = ep.supports(start, desc, halves[desc][1])
        for b in range(2):
            assert masks["external", b] == {r[b] for r in rows} - {0}
    tested = zero = external = singles = both_zero = 0
    for state, keys in by_state.items():
        for g in gates:
            other = step(state, g)
            delta = sum(a != b for i in range(2) for a, b in zip(state[i], other[i]))
            assert delta <= sum(i < 2 for edge in g for i in edge)
            cut = tuple(other[i][b] for b in range(2) for i in range(2))
            for key in keys:
                # One start means only the left support is constrained.
                assert (
                    len(ep.test_middle(halves[key], (None, cut, None), (start,))) == 6
                )
                singles += 1
                zero += int(delta == 1 and any(max(e) < 2 for e in g))
                for end in by_state.get(other, ()):
                    assert (
                        len(ep.test_middle(halves[key], halves[end], (start, start)))
                        == 6
                    )
                    tested += 1
                    both_zero += int(delta == 1 and any(max(e) < 2 for e in g))
                    external += int(any(min(e) >= 2 for e in g))
    assert zero and external
    print(
        json.dumps(
            dict(
                physical_pairs=625,
                profiles=len(actual),
                middle=tested,
                single_side=singles,
                both_one_visible=both_zero,
                one_visible=zero,
                exterior_gate=external,
                witness_inputs=96,
            )
        )
    )


if __name__ == "__main__":
    main()
