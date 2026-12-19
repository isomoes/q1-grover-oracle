"""Can local consistency alone certify a forced first layer?

Each option at a wire has three codes (outer, inner, partner_outer).
The last code records the outer choice of the inner partner. Use the
signed endpoints of width.py; no whole matching is chosen here.
"""

from width import actual, apply, dual, report, require, unit
from saturated import shifted


def change(state, code, other):
    f, h = state
    return (f ^ other[0], h) if code > 0 else (f, h ^ other[1])


def opposite(j, code):
    return -j - 1 if code > 0 else j + 1


def compatible(j, s, k, t):
    if abs(s) == k + 1 or abs(t) == j + 1:
        return abs(s) == k + 1 and t == opposite(j, s)
    return not s or abs(s) != abs(t)


def trajectories(f, h, check_pair):
    start = list(zip(f, h, strict=True))
    n = len(start)
    outer = []
    for j, a in enumerate(start):
        row = {0: a}
        for k, b in enumerate(start):
            if k != j:
                for s in (k + 1, -k - 1):
                    row[s] = change(a, s, b)
        outer.append(row)
    result = []
    for j, row in enumerate(outer):
        options = {}
        for s, a in row.items():
            options[s, 0, 0] = a
            for k, states in enumerate(outer):
                if j != k:
                    for t, b in states.items():
                        if check_pair and not compatible(j, s, k, t):
                            continue
                        for c in (k + 1, -k - 1):
                            options[s, c, t] = change(a, c, b)
                if not check_pair or (not s if j == k else compatible(j, s, k, 0)):
                    for c in (n + k + 1, -n - k - 1):
                        options[s, c, 0] = change(a, c, start[k])
        result.append(options)
    return result


def prune(rows, other):
    n = len(rows)
    choices = [{s for s, _, _ in row} for row in rows]
    result = []
    for j, row in enumerate(rows):
        new = {}
        reach = set(other[j].values())
        for (s, c, t), z in row.items():
            if z not in reach:
                continue
            if s and opposite(j, s) not in choices[abs(s) - 1]:
                continue
            if abs(c) > n:
                if 0 not in choices[abs(c) - n - 1]:
                    continue
            elif c and (t, opposite(j, c), s) not in rows[abs(c) - 1]:
                continue
            new[s, c, t] = z
        result.append(new)
    return result


def expected(n, outer, inner):
    gates, codes = actual(outer, inner, n)
    s = [0] * n
    for i, j in gates:
        s[i], s[j] = -j - 1, i + 1
    return [
        (s[j], c, s[abs(c) - 1] if 0 < abs(c) <= n else 0) for j, c in enumerate(codes)
    ]


def probe(case, n, data, word, pair):
    m = apply(n, data)
    h = dual(n, data)
    if case == "nine":
        require(m == (96, 136, 272, 285, 115, 174, 97, 138, 276), "target")
    a = trajectories(unit(n), unit(n), pair)
    b = trajectories(m, h, pair)
    p = expected(n, *word[:2])
    q = expected(n, *word[:1:-1])
    counts = []
    for iteration in range(21):
        for j in range(n):
            require(p[j] in a[j] and q[j] in b[j], "lost witness", case, iteration, j)
            require(a[j][p[j]] == b[j][q[j]], "midpoint", case, iteration, j)
        counts.append([sum(map(len, a)), sum(map(len, b))])
        if iteration == 20:
            break
        x, y = prune(a, b), prune(b, a)
        if x == a and y == b:
            break
        a, b = x, y
    outer_fixed = all({s for s, _, _ in row} == {p[j][0]} for j, row in enumerate(a))
    sends = [j for j in range(n) if all(c > n for _, c, _ in a[j])]
    if case == "identity":
        require(not sends, "identity")
    forced = (
        outer_fixed
        and len(sends) > 0
        and all({c for _, c, _ in a[j]} == {p[j][1]} for j in sends)
        and {p[j][1] - n - 1 for j in sends} == {j for j in range(n) if p[j][0] == 0}
    )
    sample = (0, 3, 6) if case == "nine" else (0,)
    report(
        case=case,
        check_pair=pair,
        counts=counts,
        forced=forced,
        outer_fixed=outer_fixed,
        send_targets=sends,
        examples=[
            dict(wire=j, count=len(a[j]), first=sorted(a[j])[:8]) for j in sample
        ],
    )


if __name__ == "__main__":
    data = (
        ((1, 2), (3, 4)),
        ((0, 3), (2, 4)),
        ((0, 1),),
        ((2, 1), (4, 3)),
        ((3, 0), (2, 4)),
    )
    word = (
        data[0] + ((0, 5),),
        data[1] + ((5, 1),),
        data[3] + ((0, 5),),
        data[4] + ((5, 1),),
    )
    for pair in (False, True):
        probe("identity", 5, ((),) * 5, ((),) * 4, pair)
        probe("five", 5, data, word, pair)
        probe("nine", 9, *shifted(3, 2, 0), pair)
