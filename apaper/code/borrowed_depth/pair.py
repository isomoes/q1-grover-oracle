"""Try to replace two relays on a fixed six-wire region, with ports reserved."""

from itertools import product

from width import act, apply, matchings, perfect, replay, report, require, unit


def read(rows):
    result = []
    used = 0
    for j, mask in enumerate(rows):
        diff = mask ^ (1 << j)
        if not diff:
            continue
        if diff & (diff - 1) or diff & (1 << j) or used & mask:
            return None
        used |= mask
        result.append((diff.bit_length() - 1, j))
    return tuple(result)


def prepare():
    layers = list(matchings(range(7)))
    require(len(layers) == 1303)
    require(read((1, 3, 5)) is None and read((2, 1)) is None)
    result = []
    for layer in layers:
        rows = act(unit(7), layer)
        require(set(read(rows)) == set(layer))
        # Right product by a matching: gather the rows with set coefficients.
        image = [0]
        for row in rows:
            image += [x ^ row for x in image]
        result.append((layer, image))
    return result


def direction(flip, x, y):
    return (y, x) if flip else (x, y)


def slots(common, mixed):
    # Columns 2 and possibly 3 already meet an exterior wire in V.
    reserved = [(7, 2)]
    if not common:
        reserved.append(direction(mixed, 8, 3))
    for v, r in product(
        matchings((0, 1, 3, 4, 6) if common else (0, 1, 6)),
        matchings((2, 3, 6)),
    ):
        if any(a == y or b == x for x, y in reserved for a, b in r):
            continue
        require(apply(11, (reserved, r)) == apply(11, (r, reserved)))
        yield v, r


def solve(prefixes, target, common, mixed):
    for v, r in slots(common, mixed):
        rows = act(act(target, r), v)
        for l, image in prefixes:
            u = read(image[x] for x in rows)
            if u is not None:
                return l, u, v, r
    return None


def check(common, mixed, l, prefixes):
    u = ((0, 4), direction(mixed, 1, 5))
    e = ((0, 2), direction(mixed, 1, 3))
    v = (direction(mixed, 4, 3),) if common else ()
    original = l, u, e, v
    target = apply(7, original)
    out = solve(prefixes, target, common, mixed)
    if out is not None:
        require(apply(7, out) == target, "action")
        require(sum(map(len, out)) <= 12 + common, "cost")
        replay(target[:6], 1, out)
        for reverse in (False, True):
            side = ((7, 2), direction(reverse, 5, 10))
            if not common:
                side += (direction(mixed, 8, 3), direction(reverse, 4, 9))
            reference = l, u, e, v + side
            trial = out[:2] + (out[2] + side, out[3])
            require(apply(11, reference) == apply(11, trial), "exterior")
    report(common=common, mixed=mixed, direct=original, result=out)


if __name__ == "__main__":
    prefixes = prepare()
    for case in product((True, False), (False, True), perfect((2, 3, 4, 5))):
        check(*case, prefixes)
