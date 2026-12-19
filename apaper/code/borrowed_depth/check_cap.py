"""Deterministic checks of cap.py. Run as a module with assertions enabled."""

from collections import Counter
from itertools import product
import json
import sys

from .budget import budget
from .cap import cap_width, compress, first_cost, witness
from .check_normalize import columns, log, matching, matchings, relay_count
from .check_tighten import ROOT, matrix
from .local_moves import reduce_one
from .normalize import Result
from .tighten import worst


def cost(word):
    return sum(map(len, word))


def immutable(layers):
    return tuple(tuple(map(tuple, layer)) for layer in layers)


def verify(n, width, word, extra, expected):
    used = matching(word, n + extra)
    assert used - set(range(n)) == set(range(n, n + extra))
    assert columns(word, width) == expected


def step(n, k, word, width, expected):
    result = reduce_one(n, word)
    if result is None:
        assert 2 * cost(word) - n >= (18 if k == 1 else 29)
        return None
    touched = matching(result, n + k) - set(range(n))
    assert len(touched) < k and len(result) == 4 and cost(result) <= cost(word)
    verify(n, width, result, len(touched), expected)
    assert relay_count(n, result) == len(touched)
    return result, len(touched)


def check(n, b, layers, local=False):
    word = immutable(layers)
    width, g = n + b, cost(word)
    matching(word, width)
    expected = columns(word, width)
    assert all(x < (1 << n) for x in expected[:n])
    assert expected[n:] == tuple(1 << i for i in range(n, width))
    old, out = budget(n, b, layers), compress(n, b, layers)
    assert immutable(layers) == word
    assert type(out) is Result and out.data == old.data
    assert out.relays == old.relays == relay_count(n, word)
    assert len(out.four) == len(word) <= 4 and len(out.data) <= 5
    assert cost(out.four) <= cost(old.four) <= g
    assert cost(out.data) + 3 * out.relays <= g
    limit = cap_width(n, g)
    assert 0 <= out.borrowed <= min(b, old.borrowed, limit)
    if old.borrowed <= limit:
        assert out == old
    for form in (old, out):
        verify(n, width, form.four, form.borrowed, expected)
    verify(n, width, out.data, 0, expected)
    if local and old.borrowed:
        assert old.borrowed in (1, 2)
        first = step(n, old.borrowed, old.four, width, expected)
        if old.borrowed > limit:
            assert first == (out.four, out.borrowed)
        if first is not None and first[1]:
            step(n, first[1], first[0], width, expected)
    return old, out


def seeds():
    with open(ROOT + "profile/profiles.jsonl") as f:
        for r in map(json.loads, f):
            if not r["control"] and r["n"] != 8:
                yield r
    with open(ROOT + "pair/revisit-02.jsonl") as f:
        for r in map(json.loads, f):
            if r.get("index") in (1, 2):
                yield r


def control():
    bad = [
        (compress, (-1, 0, [])),
        (compress, (0, False, [])),
        (compress, (3, 0, [[(0, 1), (2, 1)]])),
        (compress, (2, 0, [[(1, 1)]])),
        (compress, (1, 1, [[(0, 1)]])),
        (compress, (1, 1, [[(1, 0)]])),
        (compress, (2, 0, [[]] * 5)),
        (cap_width, (False, 0)),
        (cap_width, (9, True)),
        (cap_width, (8, -1)),
        (first_cost, (-1, 2)),
        (first_cost, (7, False)),
        (first_cost, (4, 0)),
        (witness, (6, 2)),
        (witness, (10, 3)),
    ]
    for fn, args in bad:
        try:
            fn(*args)
        except ValueError:
            continue
        raise AssertionError((fn.__name__, args))
    check(0, 0, [])
    check(1, 2, [[(1, 2)], [(1, 2)]])
    check(2, 1, [[(0, 1)], [(1, 0)], [(0, 1)]])
    costs = []
    for r in seeds():
        n, k = r["n"], r["r"]
        word = witness(n, k)
        assert word == immutable(r["borrowed"])
        g = cost(word)
        assert first_cost(n, k) == g and cap_width(n, g - 1) == k - 1
        assert cap_width(n, g) == k
        _, out = check(n, k, word, local=k <= 2)
        assert out.borrowed == k and cost(out.four) == g
        assert matrix(n, out.four) == tuple(r["rows"])
        costs.append((n, k, g))
    assert sorted(costs) == [
        (5, 1, 12),
        (6, 1, 12),
        (8, 2, 19),
        (9, 2, 19),
        (9, 3, 24),
        (12, 4, 32),
        (15, 5, 40),
    ]
    word = expand(
        10,
        "AA",
        (5, 4),
        ((2, 6), (3, 7), (4, 5)),
        ((0, 1), (4, 5)),
        ((6, 8),),
        ((7, 9),),
    )
    old, out = check(10, 2, word, local=True)
    assert (old.borrowed, out.borrowed, cost(word), cost(out.four)) == (2, 1, 19, 17)
    assert reduce_one(10, out.four) is None
    log(rejected=len(bad), short=3, seeds=sorted(costs), ten=[word, out.four])


def check_witness(n, k, expected):
    word = witness(n, k)
    assert cost(word) == expected
    assert matching(word, n + k) == set(range(n + k))
    _, out = check(n, k, word)
    assert out.relays == out.borrowed == k and cost(out.four) == expected
    assert cost(out.data) == expected - 3 * k and len(out.data) == 5
    assert cap_width(n, expected - 1) < k == cap_width(n, expected)


def family():
    # A separate, finite unbounded-knapsack calculation. No closed form
    # for costs, residue cases or saturation enters this recursion.
    items = [(r["n"], r["r"], cost(r["borrowed"])) for r in seeds()]
    items.extend([(2, 0, 1), (3, 0, 2)])
    best = [{0: 0}]
    widths = costs = words = 0
    for n in range(129):
        if n:
            row = {}
            for size, count, gates in items:
                if size > n:
                    continue
                for j, base in best[n - size].items():
                    key = j + count
                    row[key] = min(row.get(key, base + gates), base + gates)
            best.append(row)
        by_k = best[n]
        assert worst(n) == max(by_k, default=0)
        for k in range(1, n + 2):
            assert first_cost(n, k) == by_k.get(k)
            costs += 1
            if k in by_k:
                check_witness(n, k, by_k[k])
                words += 1
        for g in range(3 * n + 3):
            assert cap_width(n, g) == max(
                (j for j, c in by_k.items() if c <= g), default=0
            )
            widths += 1
        log(n=n, costs=[by_k[k] for k in sorted(by_k) if k])
    large = []
    for k, pad in product((256, 257, 258), (0, 2, 3)):
        n = 3 * k + pad
        expected = 8 * k + max(0, pad - 1)
        check_witness(n, k, expected)
        large.append((n, k, expected))
    log(cost_checks=costs, width_checks=widths, witnesses=words, large=large)


class Counts:
    def __init__(self):
        self.counts = Counter()
        self.example = None

    def add(self, n, b, word):
        try:
            old, out = check(n, b, word, local=True)
            assert old.borrowed == b > cap_width(n, cost(word))
            self.counts[b, out.borrowed, cost(word) - cost(out.four)] += 1
            if self.example is None:
                self.example = [n, word, out.four]
        except Exception:
            log(failed=word, n=n, b=b)
            raise

    def finish(self, name, number, **extra):
        assert sum(self.counts.values()) == number
        log(
            group=name,
            checked=number,
            first=self.example,
            by_width_and_saving=[(*k, v) for k, v in sorted(self.counts.items())],
            **extra,
        )


def sparse():
    for name, k, number in (("one", 1, 256), ("two", 2, 1152)):
        table = Counts()
        expensive = 0
        with open(ROOT + "sparse/" + name + ".jsonl") as f:
            for record in map(json.loads, f):
                if not record.get("index"):
                    continue
                word = immutable(record["borrowed"])
                assert record["r"] == k and matrix(8, word) == tuple(record["rows"])
                expensive += int(cost(record["smaller"]) > cost(word))
                for rev, dual in product((False, True), repeat=2):
                    schedule = tuple(
                        tuple((j, i) if dual else (i, j) for i, j in layer)
                        for layer in (word[::-1] if rev else word)
                    )
                    table.add(8, k, schedule)
        assert expensive == (27 if k == 1 else 0)
        table.finish(name, 4 * number, exceeded_before=expensive)


def expand(n, kinds, q, left, right, u=(), v=()):
    """Fixed x=(0,1), y=(2,3), p=(4,5). Type B reverses each local gate."""
    layers = list(map(list, (left, u, v, right)))
    for x, kind in enumerate(kinds):
        y, p, w = x + 2, x + 4, n + x
        for layer, terms in zip(
            layers, (((x, w),), ((x, p), (w, y)), ((q[x], y), (x, w)), ((w, y),))
        ):
            layer.extend((i, j) if kind == "A" else (j, i) for i, j in terms)
    return immutable(layers)


def perfect(positions):
    return [t for t in matchings(positions) if len(t) * 2 == len(positions)]


def contacts():
    kinds = ("AA", "AB", "BA", "BB")
    left, right = perfect((2, 3, 4, 5)), perfect((0, 1, 4, 5))
    assert len(left) == len(right) == 12
    closed = Counts()
    for t, l, r, q in product(kinds, left, right, ((4, 5), (5, 4))):
        closed.add(8, 2, expand(8, t, q, l + ((6, 7),), r))
    closed.finish("closed", 4 * 12 * 12 * 2)

    unequal = Counts()
    for q in ((5, 6), (6, 4), (6, 7)):
        for j in (7,) if q == (6, 7) else (7, 8):
            n = j + 1
            x = (6, 7)
            y = (4, 5) if q == (6, 7) else (4 if q == (5, 6) else 5, j)
            for t, l, r, u, v in product(
                kinds, left, perfect((0, 1, *q)), (x, x[::-1]), (y, y[::-1])
            ):
                unequal.add(n, 2, expand(n, t, q, l, r, (u,), (v,)))
    unequal.finish("different", 5 * 4 * 12 * 12 * 4)

    open_side = Counts()
    exits = [l for l in perfect((2, 3, 4, 5, 6, 7)) if all(min(e) < 6 for e in l)]
    assert len(exits) == 96
    for t, l, r, edge, slot in product(kinds, exits, right, ((6, 7), (7, 6)), (1, 2)):
        u, v = ((edge,), ()) if slot == 1 else ((), (edge,))
        word = expand(8, t, (5, 4), l, r, u, v)
        for schedule in (word, word[::-1]):
            open_side.add(8, 2, schedule)
    open_side.finish("outside", 4 * 96 * 12 * 2 * 2 * 2)


def boundary():
    class Miscount(list):
        def __len__(self):
            return 0

    sample = witness(5, 1)
    for bad in (
        Miscount(sample),
        list(map(Miscount, sample)),
        [[Miscount(gate) for gate in layer] for layer in sample],
    ):
        try:
            compress(5, 1, bad)
        except ValueError:
            continue
        raise AssertionError("container subclass")
    log(rejected_subclasses=3)

    one = (
        ((1, 5), (2, 4), (0, 6)),
        ((0, 2), (3, 4), (6, 1)),
        ((3, 1), (2, 5), (0, 6)),
        ((0, 4), (3, 5), (6, 1)),
    )
    two = expand(
        9, "AA", (5, 4), ((2, 6), (3, 7), (4, 5)), ((0, 1), (4, 5), (6, 8)), ((6, 7),)
    )
    for n, k, base, threshold in ((6, 1, one, 18), (9, 2, two, 29)):
        assert 2 * cost(base) - n == threshold
        for pad, rev, dual in product((0, 1), repeat=3):

            def index(i):
                return i if i < n else i + pad

            word = tuple(
                tuple(
                    (index(j), index(i)) if dual else (index(i), index(j))
                    for i, j in layer
                )
                for layer in (base[::-1] if rev else base)
            )
            size = n + pad + k
            result = step(n + pad, k, word, size, columns(word, size))
            assert (result is None) == (pad == 0)
            _, out = check(n + pad, k, word, local=True)
            log(
                n=n + pad,
                k=k,
                excess=threshold - pad,
                reverse=rev,
                dual=dual,
                blocked=result is None,
                borrowed=out.borrowed,
            )

    with open(ROOT + "profile/profiles.jsonl") as f:
        cases = list(map(json.loads, f))
    with open(ROOT + "pair/revisit-02.jsonl") as f:
        cases.extend(row for row in map(json.loads, f) if "index" in row)
    with open(ROOT + "spectrum/spread.jsonl") as f:
        cases.extend(row for row in map(json.loads, f) if row["case"] == "spread-65")
    assert len(cases) == 15
    alternatives = 0
    for i, row in enumerate(cases):
        n, k = row["n"], row.get("r", 2)
        word = immutable(row["borrowed"])
        _, out = check(n, k, word, local=k in (1, 2))
        assert matrix(n, word) == tuple(row["rows"])
        if "smaller" in row:
            narrower = immutable(row["smaller"])
            check(n, row["smaller_width"], narrower)
            assert columns(narrower, n + k) == columns(word, n + k)
            alternatives += 1

        def label(j):
            return n - 1 - j if j < n else n + 2 * (n + k - 1 - j)

        noise = ((n + 2 * k, n + 2 * k + 1),)
        enlarged = tuple(
            tuple((label(a), label(b)) for a, b in layer) + (noise if t < 2 else ())
            for t, layer in enumerate(word)
        )
        _, other = check(n, 2 * k + 2, enlarged, local=k in (1, 2))
        assert other.relays == out.relays
        log(
            case=i,
            n=n,
            k=k,
            cost=cost(word),
            borrowed=out.borrowed,
            relabeled=other.borrowed,
            known_smaller=row.get("smaller_width"),
        )
    assert alternatives == 2


def containers():
    """Type validation must not dispatch to user-defined equality."""

    class Equal(type):
        def __eq__(cls, other):
            return True

    class FakeList(list, metaclass=Equal):
        def __len__(self):
            return 0

    class FakeTuple(tuple, metaclass=Equal):
        def __len__(self):
            return 0

    sample = witness(5, 1)
    expected = compress(5, 1, sample)
    valid = 0
    for outer, layer, gate in product((list, tuple), repeat=3):
        word = outer(layer(map(gate, row)) for row in sample)
        assert check(5, 1, word)[1] == expected
        valid += 1

    outcomes = {}
    for cls in (FakeList, FakeTuple):
        entries = []
        for bad in (
            cls(sample),
            tuple(map(cls, sample)),
            tuple(tuple(map(cls, row)) for row in sample),
        ):
            try:
                compress(5, 1, bad)
            except (ValueError, RuntimeError) as exc:
                entries.append(type(exc).__name__)
            else:
                entries.append("accepted")
        outcomes[cls.__name__] = entries
    log(valid=valid, outcomes=outcomes)
    assert valid == 8 and all(v == ["ValueError"] * 3 for v in outcomes.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    {
        "control": control,
        "family": family,
        "sparse": sparse,
        "contacts": contacts,
        "boundary": boundary,
        "containers": containers,
    }[sys.argv[1]]()
