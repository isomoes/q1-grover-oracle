"""Check coverage of all 32 partitions, including any prespecified early stops."""

import json
from pathlib import Path
import sys

from search import PARTS, apply, groups, middle, report, require


def main(folder):
    def load(name):
        require((folder / (name + ".exit")).read_bytes() == b"0\n", name)
        require(not (folder / (name + ".stderr")).read_bytes(), name)
        return [
            json.loads(x)
            for x in (folder / (name + ".jsonl")).read_bytes().splitlines()
        ]

    control = load("control")
    require(len(control) == 8 and control[0]["controls"] == "passed", "control")
    require([x["n"] for x in control[3:]] == list(range(5)), "control widths")
    count = sum(1 for _ in groups())
    size = sum(1 for _ in middle())
    totals = {g: [0, 0, 0] for g in (13, 14, 15)}
    candidates = []
    seen = set()
    processed = 0
    for part in range(PARTS):
        *rows, summary = load(f"part-{part:02d}")
        require(summary["part"] == part, part)
        done = summary["processed"]
        processed += done
        capacity = len(range(part, count, PARTS))
        require(0 < done <= capacity, part)
        if summary["complete"]:
            require(done == capacity and summary["groups"] == count, part)
        else:
            candidate = rows.pop()
            require(candidate["serial"] == (done - 1) * PARTS + part, candidate)
            require(candidate["candidate"] in range(size), candidate)
            require(sum(map(len, candidate["pure"])) > candidate["cap"], candidate)
            require(list(apply(8, candidate["pure"])) == candidate["matrix"], candidate)
            require(
                list(apply(9, candidate["four"])) == candidate["matrix"] + [256],
                candidate,
            )
            candidates.append(part)
        require(
            sum(row[2] for row in summary["totals"].values())
            == (not summary["complete"]),
            part,
        )
        for g, counts in totals.items():
            for i, c in enumerate(summary["totals"][str(g)]):
                counts[i] += c
        for row in rows:
            require(
                row["serial"] % PARTS == part and row["serial"] // PARTS < done, row
            )
            require(list(apply(9, row["four"])) == row["matrix"] + [256], row)
            require(sum(map(len, row["four"])) == row["cap"], row)
            seen.add(row["first"])
    if not candidates:
        require(processed == count, "incomplete search")
    report(
        middle=size,
        sampled=sorted(seen),
        groups=count,
        processed=processed,
        totals=totals,
        candidates=candidates,
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
