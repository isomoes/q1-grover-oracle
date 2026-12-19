"""Select full-width proof certificates for the smaller gate cap."""

import io
import json
from contextlib import redirect_stdout

from emit import emit
from screen import ROOT, cases, screen
from width import apply, dual, replay, report, require


def inputs():
    *_, raw8, raw9 = (ROOT / "fourteen/both.out").read_bytes().splitlines()
    a, b = json.loads(raw8), json.loads(raw9)
    (pure,), (borrowed,) = a["optimal"], b["optimal"]
    m = tuple(a["rows"])
    require(tuple(b["rows"]) == m + (256,), "data")
    yield 8, 0, m, pure
    yield 8, 1, m, borrowed
    data = [layer[:] for layer in pure]
    data[-1].append([7, 8])
    extra = [[[(j if j < 8 else 9) for j in e] for e in l] for l in borrowed]
    extra[0].append([7, 8])
    yield 9, 0, m + (384,), data
    yield 9, 1, m + (384,), extra


def check(n, b, m, word):
    N = n + b
    require(sum(map(len, word)) == 7 + n - b and len(word) == 4, word)
    require(apply(N, word) == m + ((1 << n,) if b else ()), word)
    replay(m, b, word)
    dual_rows = dual(N, word)
    replay(dual_rows[:n], b, [[(y, x) for x, y in layer] for layer in word])
    report(data=n, borrow=b, matrix=m, dual=dual_rows[:n], word=word, **screen(N, word))


def main():
    for p, n, word in cases():
        if p != 18:
            continue
        r = screen(n, word)
        out = io.StringIO()
        with redirect_stdout(out):
            emit(p, n, 1, word)
        require(
            out.getvalue().encode()
            == (ROOT / f"emit-01/workspace-{n}.lean").read_bytes(),
            n,
        )
        require(
            r["pairs"] == (94 if n == 8 else 638) and r["lower"][2] == 2 * (24 - n), n
        )
        report(control=n, code=True, **r)
    for args in inputs():
        check(*args)


if __name__ == "__main__":
    main()
