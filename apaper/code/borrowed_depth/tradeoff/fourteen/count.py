"""Burnside check on endpoint orbits for each fixed middle representative."""

from check import search

total = 0
for i, ((u, v), others) in enumerate(search.middle()):
    left = search.outer(True, u, v)
    right = search.outer(False, u, v)
    need = search.WIRE - search.touch(u) - search.touch(v)
    fixed = [0] * (len(others) + 1)
    for a in (2, 3):
        b = 10 - len(u) - len(v) - a
        for l, x in left[a]:
            for r, y in right.get(b, []):
                if not need <= x | y:
                    continue
                fixed[0] += 1
                for j, t in enumerate(others, 1):
                    fixed[j] += search.transform((l, r), t) == (l, r)
    n, rem = divmod(sum(fixed), len(fixed))
    assert rem == 0
    total += n
    print(i, n, fixed)
print("total", total)
