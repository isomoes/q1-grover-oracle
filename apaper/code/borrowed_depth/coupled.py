"""Couple the two matching domains before checking the remaining outer pairs."""

from itertools import product
import json

from profiles import board, meet
from refine import agrees, matchings, pairs_at, row
from regional import ROOT
from spectrum import paired
from width import report, require, unit


def allowed(start, end, domains, j, s, t):
    rows = [set(), set(), set(), set()]
    for i, pairs in enumerate(domains):
        found = False
        for a, b in pairs:
            if agrees(j, s, i, a) and agrees(j, t, i, b):
                found = True
                for x, v in zip(rows, row(start, i, a) + row(end, i, b), strict=True):
                    x.add(v)
        if not found:
            return False
    x, y = (a ^ b for a, b in zip(row(start, j, s), row(end, j, t), strict=True))
    return (
        not x
        or not y
        or (x in rows[0] and y in rows[3])
        or (x in rows[2] and y in rows[1])
    )


def check(record):
    n = record["n"]
    start = list(zip(unit(n), unit(n)))
    end = list(zip(record["rows"], record["dual"]))
    front, back = record["rounds"][min(4, len(record["rounds"])) - 1]
    domains = [sorted(pairs_at(start, end, i, front, back)) for i in range(n)]
    stages = []
    sizes = []
    for _ in range(20):
        for l, r, _, _ in record["solutions"]:
            require(
                all((l[i], r[i]) in d for i, d in enumerate(domains)), "lost witness"
            )
        stages.append(domains)
        sizes.append(sum(map(len, domains)))
        smaller = [
            [(s, t) for s, t in d if allowed(start, end, domains, j, s, t)]
            for j, d in enumerate(domains)
        ]
        if smaller == domains:
            break
        domains = smaller
    else:
        raise ValueError("not stable")
    choices = [[sorted({p[i] for p in d}) for d in domains] for i in (0, 1)]
    left, right = (list(matchings(d)) for d in choices)
    require(len(left) * len(right) <= 10**6, "budget")
    visible = []
    contacts = 0
    for l, r in product(left, right):
        a, b = board(start, l), board(end, r)
        if not meet(a, b):
            continue
        contacts += 1
        dom = [paired(1, a[0], b[0], l, r, j) for j in range(n)]
        if all(dom):
            ok = bool(
                l[4]
                and l[5]
                and r[4]
                and r[5]
                and dom[:4] == [[(-5, -3)], [(-6, -4)], [(1, 6)], [(2, 5)]]
            )
            clash = dom[1] == [(-2, -2)] and dom[3] == [(2, 5)]
            visible.append(dict(l=l, r=r, forced=ok, conflict=clash))
    witnessed = {(e["l"], e["r"]) for e in visible if not e["conflict"]}
    for l, r, _, _ in record["solutions"]:
        require((tuple(l), tuple(r)) in witnessed, "dropped solution")
    success = all(e["forced"] or e["conflict"] for e in visible)
    require(record["case"] not in (3, 5) or not success, "negative control")
    require(record["case"] != 1 or success, "positive control")
    report(
        case=record["case"],
        sizes=sizes,
        choices=choices,
        stages=stages,
        matchings=[len(left), len(right)],
        contacts=contacts,
        visible=visible,
        success=success,
    )


if __name__ == "__main__":
    with open(ROOT + "multipath.jsonl") as stream:
        for record in map(json.loads, stream):
            if record["case"] in (1, 3, 5, 2):
                check(record)
