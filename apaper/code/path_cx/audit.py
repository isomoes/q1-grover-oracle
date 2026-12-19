"""Aggregate the frozen run and check the follow-up claims in theory/path-cx.md."""

from itertools import product
import json
import sys

import synthesis


def compact(labels):
    """Return center keys and unit costs directly from Z D* P gaps (§6)."""
    path = "Z" + labels + "P"
    terminals = [i for i, c in enumerate(path) if c != "D"]
    for u, v in zip(terminals, terminals[1:]):
        if path[u] == "Z" and path[v] == "P":
            gap = v > u + 1
            h = path[:u].count("P") + path[v + 1 :].count("Z")
            key = f"V{u + 1}" if gap else f"E{u}"
            yield key, 2 * len(labels) + 1 + 2 * (h + labels.count("D")) - gap


def cut_test(labels, budget):
    """Keep track of any earlier violation of the left bound."""
    earlier = False
    for source, target, limit in zip("Z" + labels, labels + "P", budget, strict=True):
        left = 2 if source == "Z" else 4
        right = 2 if target == "P" else 4
        floor = 1 if left == right == 2 else min(left, right)
        if limit < floor or (earlier and limit < right):
            return False
        earlier |= limit < left
    return True


def check(row):
    labels = row["labels"]
    d = len(labels) + 1
    counts = {
        key: tuple(word.count(i) for i in range(d))
        for key, word in row["words"].items()
    }
    unique = set(counts.values())
    # Independent all-pairs test; do not reuse search.minimal or its ordering.
    minimal = {
        v
        for v in unique
        if not any(
            u != v and all(x <= y for x, y in zip(u, v, strict=True)) for u in unique
        )
    }
    gaps = list(compact(labels))
    if (
        len(gaps) != len(minimal)
        or {counts[key] for key, _ in gaps} != minimal
        or any(sum(counts[key]) != cost for key, cost in gaps)
        or sorted(minimal) != list(map(tuple, row["profiles"]))
        or min(map(sum, minimal)) != row["bfs"]
        or row["bfs"] != len(row["witness"])
        or row["predicted"] != row["bfs"]
        or row["local_bound"] > row["bfs"]
        or not 0 <= row["max_error"] <= 1e-12
    ):
        raise ValueError(("row", row, gaps, minimal))

    frontier = row["search_profiles"]
    if d > 5:
        if frontier is not None:
            raise ValueError(("unexpected frontier", labels))
        return 0, 0
    if frontier != row["profiles"]:
        raise ValueError(("frontier", labels, frontier))

    budgets = prices = 0
    for budget in product(range(5), repeat=d):
        feasible = any(
            all(x <= b for x, b in zip(v, budget, strict=True)) for v in frontier
        )
        if cut_test(labels, budget) != feasible:
            raise ValueError(("budget", labels, budget, feasible))
        budgets += 1
    for price in product((0, 1, 3), repeat=d):
        best = min(sum(x * w for x, w in zip(v, price, strict=True)) for v in frontier)
        cost, center = min(synthesis.costs(labels, price))
        key = "%s%d" % center
        actual = sum(price[i] for i in row["words"][key])
        if cost != best or cost != actual:
            raise ValueError(("price", labels, price, cost, best, actual))
        if labels == "PZD" and price == (3, 1, 1, 1):
            if (key, cost, sum(counts[key])) != ("E0", 13, 11):
                raise ValueError(("PZD", key, cost, counts[key]))
        prices += 1
    return budgets, prices


def main(filename):
    with open(filename, encoding="utf-8") as f:
        records = [json.loads(line) for line in f]
    controls = records[0]["controls"]
    if not (controls["wrong_phase"] > 1e-12 and controls["wrong_data"] > 1e-12):
        raise ValueError(("controls", controls))
    cases = words = fronts = budgets = prices = 0
    for d in range(1, 7):
        rows = [r for r in records if "labels" in r and len(r["labels"]) + 1 == d]
        matrices = [r["matrices"] for r in records if r.get("d") == d]
        expected = ["".join(s) for s in product("ZPD", repeat=d - 1)]
        if [r["labels"] for r in rows] != expected or matrices != [
            2 ** (d * (d + 1) // 2)
        ]:
            raise ValueError(("coverage", d))
        for row in rows:
            b, p = check(row)
            budgets += b
            prices += p
        nwords = sum(len(r["words"]) for r in rows)
        nfronts = sum(r["search_profiles"] is not None for r in rows)
        gaps = [r["bfs"] - r["local_bound"] for r in rows]
        print(
            json.dumps(
                dict(
                    d=d,
                    cases=len(rows),
                    matrices=matrices[0],
                    words=nwords,
                    frontiers=nfronts,
                    below=sum(x > 0 for x in gaps),
                    max_gap=max(gaps),
                    max_error=max(r["max_error"] for r in rows),
                )
            ),
            flush=True,
        )
        cases += len(rows)
        words += nwords
        fronts += nfronts
    summary = dict(mode="full", cases=cases, words=words, frontiers=fronts)
    if records[-1] != summary or len(records) != cases + 8:
        raise ValueError(("summary", records[-1], summary))
    print(json.dumps(dict(compact=cases, budgets=budgets, prices=prices)))


if __name__ == "__main__":
    main(sys.argv[1])
