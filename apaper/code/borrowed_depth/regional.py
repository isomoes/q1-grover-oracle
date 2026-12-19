"""Resynthesise a CNOT region including all its wires and any borrowed wire.

The two variables at each wire describe two layers from the input and two
layers undone from the output.  A label consists of a primal row and a row of
the inverse transpose.  No projection, relay template, or library solver is
used in the feasibility test.  See the borrowed-pair protocols.
"""

from functools import cache
from itertools import permutations, product
import json
import sys

from profiles import witnesses
from width import apply, dual, replay, report, require, unit


ROOT = "apaper/result/2026-12-18-borrowed-pair/"
EMPTY = ((),) * 4


def opposite(i, s):
    return -i - 1 if s > 0 else i + 1


@cache
def halves(n, i):
    """Relative row pairs indexed by the masks on entering a half.

    A positive code indicates a target.  Only the component of the inner
    partner needed by the current wire is recorded: a primal change iff
    partner and current codes are positive, dual iff both are negative.
    Repeating the same directed gate in adjacent layers is dispensable.
    """
    table = {}
    bit = 1 << i
    others = [j for j in range(n) if j != i]
    ports = [0] + [s for j in others for s in (j + 1, -j - 1)]
    for s in ports:
        a = bit ^ (1 << (s - 1)) if s > 0 else bit
        b = bit ^ (1 << (-s - 1)) if s < 0 else bit
        table.setdefault((a, b), []).append((s, 0, 0, 0))
        for c in ports[1:]:
            if c == s:
                continue
            j = abs(c) - 1
            own = s if s * c < 0 else 0
            # When both gates use the same two wires in opposite directions,
            # the inner partner must have been the other end of the outer gate.
            if c == -s:
                changes = (opposite(i, s),)
            else:
                changes = [0] + [
                    t for t in ports if t * c > 0 and abs(t) not in (j + 1, abs(s))
                ]
            for t in changes:
                other = 1 << j
                if t:
                    other ^= 1 << (abs(t) - 1)
                label = (a ^ other, b) if c > 0 else (a, b ^ other)
                table.setdefault(label, []).append((s, c, t, own))
    return table


def images(rows):
    masks = [0]
    for row in rows:
        masks.extend([v ^ row for v in masks])
    return masks


def allowed(row, i, outer, inner):
    for s, c, t, own in row:
        if s and (i in outer or abs(s) - 1 in outer):
            continue
        if c and (i in inner or abs(c) - 1 in inner):
            continue
        if t and (abs(c) - 1 in outer or abs(t) - 1 in outer):
            continue
        yield s, c, t, own


def initial(m, h, locked):
    f, g = images(m), images(h)
    n = len(m)
    left, right = [], []
    for i in range(n):
        table = halves(n, i)
        a, b = [], []
        for (x, y), suffix in table.items():
            key = (f[x], g[y])
            prefix = table.get(key)
            if prefix is None:
                continue
            a.extend((*p, key) for p in allowed(prefix, i, locked[0], locked[1]))
            b.extend((*p, key) for p in allowed(suffix, i, locked[3], locked[2]))
        left.append(a)
        right.append(b)
    return left + right


def prune(rows, cap):
    n = len(rows) // 2
    while True:
        if not all(rows):
            return None
        outer, inner, labels = [], [], []
        mandatory = 0
        for row in rows:
            outer.append({x[0] for x in row})
            inner.append({x[1:4] for x in row})
            labels.append({x[4] for x in row})
            mandatory += min(bool(x[0]) + bool(x[1]) for x in row)
        if mandatory > 2 * cap:
            return None
        # A forced gate imposes the reciprocal code at its partner.
        for i in range(2 * n):
            j, base = i % n, i - i % n
            if len(outer[i]) == 1:
                (s,) = outer[i]
                if s:
                    outer[base + abs(s) - 1].intersection_update((opposite(j, s),))
            if len(inner[i]) == 1:
                ((c, t, own),) = inner[i]
                if c:
                    other = opposite(j, c), own, t
                    inner[base + abs(c) - 1].intersection_update((other,))
        if not all(outer) or not all(inner):
            return None
        changed = False
        for i, row in enumerate(rows):
            j, base = i % n, i - i % n
            reach = labels[(i + n) % (2 * n)]
            keep = [
                x
                for x in row
                for s, c, t, own, key in (x,)
                if key in reach
                and s in outer[i]
                and (c, t, own) in inner[i]
                and (not s or opposite(j, s) in outer[base + abs(s) - 1])
                and (not c or (opposite(j, c), own, t) in inner[base + abs(c) - 1])
            ]
            if not keep:
                return None
            if len(keep) < len(row):
                rows[i] = keep
                changed = True
        if not changed:
            return rows


def choose(rows, cap):
    if prune(rows, cap) is None:
        return None
    size, i = min(
        ((len(r), j) for j, r in enumerate(rows) if len(r) > 1), default=(0, 0)
    )
    if not size:
        n = len(rows) // 2
        return tuple(
            tuple((r[0][k] - 1, j) for j, r in enumerate(side) if r[0][k] > 0)
            for side, k in ((rows[:n], 0), (rows[:n], 1), (rows[n:], 1), (rows[n:], 0))
        )
    for choice in sorted(rows[i], key=lambda x: bool(x[0]) + bool(x[1])):
        sub = rows.copy()
        sub[i] = [choice]
        result = choose(sub, cap)
        if result is not None:
            return result
    return None


def verify(n, data, answer, cap, locked):
    m = apply(n, data)
    require(len(answer) == 4 and sum(map(len, answer)) <= cap, "cost")
    require(apply(n, answer) == m, "matrix")
    for layer, ports in zip(answer, locked, strict=True):
        require(all(a not in ports and b not in ports for a, b in layer), "locked")
    # Check columns independently by running the ordered CNOTs on bit strings.
    for j in range(n):
        x = 1 << j
        for layer in answer:
            for a, b in layer:
                x ^= ((x >> a) & 1) << b
        require(
            all(((x >> i) ^ (row >> j)) & 1 == 0 for i, row in enumerate(m)),
            "column",
            j,
        )


def solve(n, data, cap, locked=EMPTY):
    m, h = apply(n, data), dual(n, data)
    answer = choose(initial(m, h, locked), cap)
    if answer is not None:
        verify(n, data, answer, cap, locked)
    return answer


def cases():
    with open(ROOT + "ports.jsonl") as f:
        for row in map(json.loads, f):
            l, r = (tuple(map(tuple, row[key])) for key in ("l", "r"))
            e = row["extra"]
            data = (
                l,
                ((0, 4), (1, 5)),
                ((0, 2), (1, 3)),
                ((6 if e else 5, 2), (4, 3)),
                r,
            )
            lock = (row["left"], [6] if e else [], [5] if e else [], row["right"])
            yield e, data, lock, row["result"] is not None


def controls(full):
    gate = ((0, 1),)
    require(solve(2, [gate], 1) is not None, "one")
    require(solve(2, [gate], 0) is None, "budget")
    require(solve(2, [gate, gate], 0) == EMPTY, "cancel")
    require(solve(2, [gate], 1, ((0,),) * 4) is None, "blocked")
    require(solve(2, [gate, ((1, 0),)], 2) is not None, "opposite")
    for n, data, _ in witnesses():
        if n in (5, 8):
            k = len(data[2])
            cap = 12 if k == 1 else 20
            require(solve(n + k - 1, data, cap) is None, "lower", n)
            require(solve(n + k, data, cap) is not None, "upper", n)
            require(solve(n + k, data, cap - 1) is None, "cap", n)
    report(controls="passed")
    if full:
        for index, (extra, data, locked, yes) in enumerate(cases(), 1):
            n = 8 if extra else 7
            answer = solve(n, data, 12 + len(data[0]) + len(data[-1]), locked)
            require(yes == (answer is not None), "ports", index)
            if yes:
                replay(apply(n - 1, data), 1, answer)
            report(index=index, found=yes, answer=answer)
        require(index == 769, "cases")


def directed(a, b, flip):
    return (b, a) if flip else (a, b)


def attach(ports, ends):
    for signs in product((False, True), repeat=len(ends)):
        yield tuple(directed(*args) for args in zip(ports, ends, signs, strict=True))


def both():
    for extra, (l, u, e, v, r), (x, _, _, y), yes in cases():
        if extra or yes or len(x) != 2 or len(y) != 2:
            continue
        for edges in (((6, 7),), ((6, 8), (7, 9))):
            right = ((6, 7),) if len(edges) == 1 else product(*edges)
            for pair in right:
                for ends in permutations(pair):
                    for left, last in product(attach(x, (6, 7)), attach(y, ends)):
                        for variant in product(range(4), repeat=len(edges)):
                            middle = tuple(
                                tuple(
                                    directed(a, b, k % 2)
                                    for (a, b), k in zip(edges, variant, strict=True)
                                    if k // 2 == t
                                )
                                for t in (0, 1)
                            )
                            yield l + left, u + middle[0], e, v + middle[1], r + last


def canonical(data):
    """Reindex exterior wires by left endpoints and their middle partners."""
    variants = []
    for flip, reverse in product((False, True), repeat=2):
        order = data[::-1] if reverse else data
        base = (2, 3, 0, 1, 5, 4) if reverse else range(6)
        names = {i: j ^ flip for i, j in enumerate(base)}
        for part in (order[0], order[1] + order[3]):
            for x, y in sorted(
                (names[i], j)
                for edge in part
                for i, j in (edge, edge[::-1])
                if i in names and j not in names
            ):
                names[y] = len(names)
        variants.append(
            tuple(
                tuple(sorted(directed(names[a], names[b], reverse) for a, b in layer))
                for layer in order
            )
        )
    return min(variants)


def search_both():
    seen = set()
    for i, data in enumerate(both(), 1):
        item = canonical(data)
        if item in seen:
            continue
        seen.add(item)
        n = 1 + max(y for layer in item for edge in layer for y in edge)
        g = sum(map(len, item)) + 6
        require(2 * g == n + 30, "excess")
        answer = solve(n + 1, item, g)
        report(index=i, n=n, cap=g, data=item, answer=answer)
        if answer is None:
            report(stop=i, distinct=len(seen))
            return
    require(i == 34816, "population")
    report(exhausted=i, distinct=len(seen))


if __name__ == "__main__":
    mode = sys.argv[1]
    require(mode in ("control", "both"))
    controls(mode == "control")
    if mode == "both":
        search_both()
