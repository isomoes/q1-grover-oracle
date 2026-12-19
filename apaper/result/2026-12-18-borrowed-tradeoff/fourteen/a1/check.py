"""Run from an isolated source snapshot, with assertions enabled."""

import itertools
import json
from pathlib import Path
import subprocess
import sys
import types

import solve
from width import apply, unit, report

# The legacy control and regional solver are not used for the generator.
sys.modules["regional"] = types.ModuleType("regional")
import search


def candidates():
    for serial, (index, g, l, u, v, needed, last, other) in enumerate(search.groups()):
        if g != 14:
            continue
        for r, busy in last:
            if needed <= busy and not any(
                search.transform((l, r), t) < (l, r) for t in other
            ):
                data = l, u, search.DIRECT, v, r
                four = search.expand(data)
                m = apply(8, data)
                assert apply(9, four) == m + (256,) and sum(map(len, four)) == 14
                yield (
                    m,
                    apply(8, [[(b, a) for a, b in layer] for layer in data]),
                    four,
                    serial,
                    index,
                )


def batch(rows):
    text = [str(len(rows))]
    for m, d, *_ in rows:
        text.append(" ".join(map(str, m + d)))
    result = subprocess.run(
        ["./cut"],
        input="\n".join(text) + "\n",
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    for item, line in zip(rows, result.stdout.splitlines(), strict=True):
        g, *codes = map(int, line.split())
        assert 0 <= g <= 17
        if g == 17:
            assert not codes
            yield g, None
            continue
        word = tuple(
            tuple(((x >> (5 * i)) & 7, i) for i in range(8) if x & (16 << (5 * i)))
            for x in codes
        )
        assert len(word) == 4 and sum(map(len, word)) == g and apply(8, word) == item[0]
        yield g, word


def controls():
    neg = apply(
        8,
        (
            ((1, 5), (2, 4), (6, 7)),
            ((0, 2), (4, 3)),
            ((0, 1),),
            ((3, 1), (2, 5)),
            ((4, 0), (5, 3)),
        ),
    )
    pos = json.loads(Path("control.json").read_text())
    solve.verify(pos["matrix"], pos["pure"])
    solve.verify(pos["matrix"] + [256], pos["four"])
    rows = [unit(8), apply(8, (((0, 1),),)), neg, tuple(pos["matrix"])]
    out = list(batch([(m, solve.reciprocal(m)) for m in rows]))
    report(control=out)
    assert out[0][0] == 0 and out[1][0] <= 14 and [g for g, _ in out[2:]] == [17, 16]
    assert solve.Engine(8).solve(rows[-1])["minimum"] == 16
    report(passed=True)


def main():
    controls()
    counts = [0] * 4  # <=14, 15, 16, unreachable
    source = candidates()
    while rows := list(itertools.islice(source, 4096)):
        answers = list(batch(rows))
        for (m, d, four, s, i), (g, pure) in zip(rows, answers, strict=True):
            k = max(0, g - 14)
            counts[k] += 1
            if g in (15, 16) and counts[k] == 1:
                report(
                    matrix=m,
                    inverseTranspose=d,
                    four=four,
                    pure=pure,
                    minimum=g,
                    serial=s,
                    middle=i,
                    ordinal=sum(counts),
                )
                solve.verify(m + (256,), four)
                solve.verify(m, pure)
                assert solve.reciprocal(m) == d
                result = solve.Engine(8).solve(m)
                report(independent=result)
                assert (
                    result["minimum"] == g
                    and solve.canonical(pure) in result["optimal"]
                )
                if g == 16:
                    report(complete=False, counts=counts)
                    return
        if sum(counts) % 65536 == 0:
            report(prefix=counts)
    report(complete=True, counts=counts)


if __name__ == "__main__":
    assert __debug__
    main()
