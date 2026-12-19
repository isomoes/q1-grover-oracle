"""Check the budgeted solver against the archived unrestricted search."""

from itertools import product
import json
import sys

from .solve import Conflict, Solution, minimal_centers, solve


def counts(word, d):
    return tuple(word.count(i) for i in range(d))


def fits(vector, caps):
    return caps is None or all(n <= cap for n, cap in zip(vector, caps, strict=True))


def verify(row, caps, prices, result):
    """Use only search profiles and the archived, amplitude-checked gate lists."""
    frontier = row["search_profiles"]
    d = len(prices)
    if isinstance(result, Conflict):
        edges, thresholds = result
        if (
            caps is None
            or len(edges) not in (1, 2)
            or len(edges) != len(thresholds)
            or any(not 0 <= i < d for i in edges)
            or (len(edges) == 2 and edges[0] >= edges[1])
            or any(caps[i] >= t for i, t in zip(edges, thresholds))
        ):
            return False
        if len(edges) == 2 and any(
            all(v[i] > caps[i] for v in frontier) for i in edges
        ):
            return False
        return all(any(v[i] >= t for i, t in zip(edges, thresholds)) for v in frontier)

    cost, center, word = result
    if list(word) != row["words"].get("%s%d" % center):
        return False
    optimum = min(
        (
            (sum(n * p for n, p in zip(v, prices, strict=True)), sum(v))
            for v in frontier
            if fits(v, caps)
        ),
        default=None,
    )
    return (
        fits(counts(word, d), caps)
        and cost == sum(prices[i] for i in word)
        and (cost, len(word)) == optimum
    )


def controls(rows):
    if solve("") != Solution(1, ("E", 0), (0,)) or solve("", budget=[0]) != Conflict(
        (0,), (1,)
    ):
        raise ValueError("single-edge boundary")
    prices = (3, 1, 1, 1)
    caps = (4, 4, 2, 4)
    chosen = solve("PZD", budget=caps, prices=prices)
    if (
        solve("PZD", prices=prices).cost != 13
        or chosen.cost != 14
        or not verify(rows["PZD"], caps, prices, chosen)
        or verify(rows["PZD"], caps, prices, Solution(13, chosen.center, chosen.word))
    ):
        raise ValueError("price control")
    caps = (4, 2, 4, 2, 4)
    prices = (1,) * 5
    conflict = solve("PPZZ", budget=caps)
    if (
        conflict != Conflict((1, 3), (4, 4))
        or not verify(rows["PPZZ"], caps, prices, conflict)
        or verify(rows["PPZZ"], caps, prices, Conflict((1,), (4,)))
    ):
        raise ValueError("conflict control")
    for args in (
        dict(labels="?"),
        dict(labels="D", budget=[2]),
        dict(labels="", budget=[-1]),
        dict(labels="", prices=[0.5]),
        dict(labels="", prices=[-1]),
    ):
        try:
            solve(**args)
        except ValueError:
            continue
        raise ValueError(("invalid input accepted", args))
    print(json.dumps(dict(controls="passed", pzd=chosen, ppzz=conflict)), flush=True)


def main(filename):
    with open(filename, encoding="utf-8") as f:
        rows = {
            r["labels"]: r
            for r in map(json.loads, f)
            if r.get("search_profiles") is not None
        }
    controls(rows)
    for d in range(1, 6):
        tally = dict(layouts=0, uncapped=0, feasible=0, single=0, pair=0)
        prices = list(product((0, 1, 3), repeat=d))
        for letters in product("ZPD", repeat=d - 1):
            labels = "".join(letters)
            row = rows[labels]
            profiles = sorted(
                list(counts(row["words"]["%s%d" % center], d))
                for center in minimal_centers(labels)
            )
            if profiles != row["search_profiles"]:
                raise ValueError(("compact centers", labels, profiles))
            tally["layouts"] += 1
            for price in prices:
                result = solve(labels, prices=price)
                if not verify(row, None, price, result):
                    raise ValueError((labels, price, result))
                tally["uncapped"] += 1
            for budget in product(range(5), repeat=d):
                for price in prices if d <= 4 else [(3, 1, 1, 1, 1)]:
                    result = solve(labels, budget=budget, prices=price)
                    if not verify(row, budget, price, result):
                        raise ValueError((labels, budget, price, result))
                    if isinstance(result, Conflict):
                        tally["single" if len(result.edges) == 1 else "pair"] += 1
                    else:
                        tally["feasible"] += 1
        print(json.dumps(dict(d=d, **tally)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
