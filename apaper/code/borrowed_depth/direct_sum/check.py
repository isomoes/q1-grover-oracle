"""Independent verification by bit-string simulation and gate occurrence accounting."""


def apply(table, word):
    for layer in table:
        for s, t in layer:
            if word & (1 << s):
                word ^= 1 << t
    return word


def check(n, table, result, full=False):
    assert __debug__
    table = tuple(tuple(map(tuple, layer)) for layer in table)
    table += ((),) * (4 - len(table))
    out = result.layers
    assert len(out) == 4
    for layer in out:
        wires = [w for gate in layer for w in gate]
        assert len(set(wires)) == 2 * len(layer)
        assert all(0 <= x < n for x in wires)
    groups = [{x} for x in range(n)]
    for x in range(n):
        col = apply(table, 1 << x)
        assert col == apply(out, 1 << x)
        for y in range(n):
            if col >> y & 1 and groups[x] != groups[y]:
                merged = groups[x] | groups[y]
                for w in merged:
                    groups[w] = merged
    if full:
        for word in range(1 << n):
            assert apply(table, word) == apply(out, word)
    cores = [g for x, g in enumerate(groups) if len(g) > 1 and min(g) == x]
    assert tuple(tuple(sorted(g)) for g in cores) == result.cores
    clean = [set(layer) for layer in table]
    for gate in table[1]:
        if gate in table[2]:
            clean[1].remove(gate)
            clean[2].remove(gate)
    original = sum(map(len, table))
    p = original - sum(map(len, clean))
    assert p == result.removed_common
    blocks = []
    idle = set(range(n))
    assert len(result.borrowed) == len(cores)
    for core, assigned in zip(cores, result.borrowed):
        expected = set()
        for a in range(n):
            if len(groups[a]) != 1:
                continue
            # A strict identity relay repeats the same pair in alternating layers.
            if any(
                any((s, a) in clean[k] for s in core)
                and any((a, t) in clean[l] for t in core)
                for k, l in ((0, 1), (3, 2))
            ):
                touches = [{g for g in layer if a in g} for layer in clean]
                assert all(len(gs) == 1 for gs in touches)
                assert touches[:2] == touches[2:]
                expected.add(a)
        assert tuple(sorted(expected)) == assigned
        block = core | expected
        assert block <= idle
        idle -= block
        blocks.append(block)
    assert tuple(sorted(idle)) == result.idle
    base = [set() for _ in clean]
    cross = set()
    u = 0
    for k, layer in enumerate(clean):
        for s, t in layer:
            if s in idle or t in idle:
                u += 1
            elif any(s in b and t in b for b in blocks):
                base[k].add((s, t))
            else:
                cross.add((k, s, t))
    assert (u, len(cross)) == (result.removed_idle, result.crossing)
    expected_out = [layer.copy() for layer in base]
    charges = set()
    shifts = 0
    paths = set()
    for block in blocks:
        for k, i, a in cross:
            if k not in (0, 3) or i not in block:
                continue
            for l, b, j in cross:
                if b != a or j not in block or (k, l) not in ((0, 1), (3, 2)):
                    continue
                shift = any(i in gate for gate in base[l])
                dest = 3 - l if shift else l
                shifts += int(shift)
                paths.add((k, i, a, j, dest))
                expected_out[dest].add((i, j))
                charges.update(((k, i, a), (l, a, j)))
    r = len(paths)
    assert paths == set(result.returns) and r == len(result.returns)
    assert len(charges) == 2 * r <= len(cross)
    assert list(map(set, out)) == expected_out
    final = sum(map(len, out))
    assert original - final == p + u + len(cross) - r >= p + u + (len(cross) + 1) // 2
    return dict(
        g=original,
        p=p,
        u=u,
        c=len(cross),
        r=r,
        shifts=shifts,
        h=final,
        assigned=sum(map(len, result.borrowed)),
        multi=int(len(cores) > 1),
    )
