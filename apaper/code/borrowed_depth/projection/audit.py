"""Audit the saved experiments without running archived code or a search."""

from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verification"))
from records import digest, read_step, require, serial, snapshot, step


ROOT = Path("apaper/result/2026-12-18-borrowed-projection")
TRADE = ROOT.with_name("2026-12-18-borrowed-tradeoff")
PARTS = ("09", "18", "21", "23", "25")
ORDERS = [1, 1, 6, 168, 20160]


def outputs(name, script, seconds, manifest_hash, output_hash, historic=(), root=ROOT):
    path = root / name
    snapshot(path, manifest_hash, historic=historic)
    runs = []
    for label in ("workspace", "replay"):
        data = read_step(path / label)
        expected = f"{seconds} 512 python3 -EB apaper/code/borrowed_depth/projection/{script}.py \n"
        require(data["command"] == expected, label)
        runs.append(step(data, seconds, 512))
        require(digest((path / label / "stdout").read_bytes()) == output_hash, label)
    serial(runs)
    print(script, name, "peaks (bytes)", *(run[3] for run in runs))
    rows = [json.loads(line) for line in data["stdout"].splitlines()]
    require(rows.pop() == {"completed": True}, name)
    return rows


def transpose(rows):
    return [
        sum((v >> i & 1) << j for j, v in enumerate(rows)) for i in range(len(rows))
    ]


def certificate(rows, mask):
    initial = {0, *(1 << j for j in range(len(rows)))}
    forbidden = {r & mask for j, r in enumerate(rows) if mask >> j & 1}
    tags = sorted({r & mask for r in rows} - forbidden - initial)
    changed = sum(r != 1 << j for j, r in enumerate(rows))
    return dict(
        columns=mask, q=changed, r=len(tags), tags=tags, lower=changed + len(tags)
    )


def target(record, label):
    path = TRADE / (
        f"independent/attempt-01/logs/{label}.out" if label in PARTS else label
    )
    pure, extra = map(json.loads, path.read_text().splitlines()[-2:])
    rows = record["rows"]
    n = len(rows)
    require(label == record["target"] and pure["rows"] == rows, label)
    require(extra["rows"] == rows + [1 << n], label)
    require(record["upper"] == extra["minimum"] - 3, label)
    word = record["five"]
    require(len(word) == 5 and sum(map(len, word)) == record["upper"], label)
    # Compute the inverse from this five-layer word. Check both actions on
    # arbitrary data using the parity formula, independently of the gate list.
    inv = [1 << i for i in range(n)]
    for layer in reversed(word):
        free = set(range(n))
        for i, j in layer:
            free.remove(i)
            free.remove(j)
            inv[j] ^= inv[i]

    def transform(m, bits):
        return sum(((bits & row).bit_count() % 2) << i for i, row in enumerate(m))

    require(all(transform(inv, transform(rows, x)) == x for x in range(1 << n)), label)
    dual = transpose(inv)
    variants = dict(forward=rows, inverse=inv, transpose=transpose(rows), dual=dual)
    best = {}
    for kind, matrix in variants.items():
        best[kind] = max(
            (certificate(matrix, mask) for mask in range(1 << n)),
            key=lambda entry: entry["lower"],
        )
    require(record["bounds"] == best, label)
    require(record["lower"] == max(entry["lower"] for entry in best.values()), label)
    require(record["inputs"] == 4 << n, label)
    return dual


def residual(targets):
    rows = outputs(
        "residual-01",
        "residual",
        300,
        "f3787105dde8e9b60c5a7bc1182c36d6e0104b9e19e40ef77fc73a7d13a2ad67",
        "0799ae3851fc2548c8885d2f343c1079f450b9edb86ab63f8d718df97b49b3f6",
    )
    require(
        rows[:4]
        == [
            dict(control=n, maps=size, cheaper=size - 1)
            for n, size in enumerate(ORDERS[:4])
        ],
        "residual controls",
    )
    expected = {
        "fourteen/both.out": 250,
        "18": 4,
        "09": 41,
        "21": 14,
        "23": 4,
        "25": 30,
    }
    for record, (label, expanded) in zip(rows[4:], expected.items(), strict=True):
        item = targets[label]
        require(record["label"] == label and item["lower"] == 11, label)
        require(record["minimum"] == item["upper"], label)
        count, states = 0, 1
        for i, layer in enumerate(record["layers"]):
            stats = layer["result"]
            require(layer["states"] == states and layer["fuel"] == 11 - i > 0, label)
            require(
                states > 0
                and stats.keys()
                <= {"rows", "forward", "inverse", "transpose", "dual", "kept", "repeat"}
                and all(isinstance(v, int) and v > 0 for v in stats.values()),
                label,
            )
            require(layer["edges"] == states * 56 == sum(stats.values()), label)
            count += states
            states = stats.get("kept", 0)
        require(count == record["expanded"] == expanded <= 10000, label)
        if label in PARTS:
            require(
                not states and record["word"] is None and item["upper"] == 12, label
            )
            eligible = {
                kind: cert["columns"]
                for kind, cert in item["bounds"].items()
                if cert["lower"] == 11
            }
            require(
                eligible
                == {
                    "09": dict(forward=39, inverse=45),
                    "18": dict(inverse=165, transpose=67, dual=82),
                    "21": dict(forward=45, inverse=13),
                    "23": dict(forward=165, transpose=67, dual=82),
                    "25": dict(inverse=45),
                }[label],
                label,
            )
        else:
            word = record["word"]
            require(states == 1 and len(word) == len(record["layers"]) == 11, label)
            test = [1 << i for i in range(8)]
            for c, t in word:
                require(0 <= c < 8 and 0 <= t < 8 and c != t, (c, t))
                test[t] ^= test[c]
            require(test == item["rows"], label)
    print(
        "residual: positive control 11; five older targets 12;",
        sum(expected.values()) - 250,
        "states across the five, all 56 final gates per state",
    )


def surplus():
    a = outputs(
        "attempt-01",
        "surplus",
        300,
        "8587305615af98194819dfb3dfb97a7acfdb30027aefdc589d8b4bdbdc6da4de",
        "5670cf23271c99420f095c4701f22c14821370802b4c31753374302411d5ffc0",
        ("apaper/theory/borrowed-surplus.md",),
        ROOT.with_name("2026-12-19-borrowed-surplus"),
    )
    require(len(a) == 6 and a[0] == {"orders": ORDERS[:4]}, "surplus coverage")
    ctl = a[1]
    require(
        ctl["controls"]["removed_gates"] == 4
        and ctl["accounting"]["both"] == ctl["accounting"]["first_charged"] == 1,
        ctl,
    )

    def counts(data):
        require(
            data["cross_min"] == 2
            and data["min_one"] == data["min_two"] == data["min_three"] == 0,
            data,
        )
        require(
            0 <= data["one"] <= data["two"] <= data["three"] <= data["eligible"], data
        )
        require(
            max(data["deleted"], data["scc"]) <= data["touch"] <= data["eligible"]
            and 2 * data["deleted"] <= data["removed_gates"],
            data,
        )
        require(0 < data["tight_touch"] <= min(data["two"], data["touch"]), data)

    totals, words = Counter(), 0
    for n, names, cap in (
        (2, ("1+1",), 6),
        (3, ("2+1", "1+1+1"), 7),
        (4, ("3+1", "2+2", "2+1+1", "1+1+1+1"), 6),
    ):
        record = a[n]
        sizes = [(n * (n - 1)) ** i for i in range(cap + 1)]
        require(record["width"] == n and record["sizes"] == sizes, n)
        words += sum(sizes)
        require(set(record["partitions"]) == set(names), n)
        for data in record["partitions"].values():
            counts(data)
            require(data["eligible"] <= sum(sizes), n)
            totals.update(data)
    fields = ("eligible", "touch", "brief", "short", "scc", "deleted", "removed_gates")
    require(
        words == 3593487
        and tuple(totals[key] for key in fields)
        == (350361, 288528, 1656, 24426, 64744, 231588, 680256),
        totals,
    )
    pairs, entries, charges = a[-1]["pairs"], a[-1]["tests"], a[-1]["accounting"]
    counts(entries)
    require(
        pairs == ORDERS[3] ** 2
        and entries["eligible"] == 3 * pairs - 1
        and entries["deleted"] == pairs == entries["scc"] + 1
        and entries["removed_gates"] == 2 * pairs
        and entries["touch"] == 2 * pairs - 1,
        entries,
    )
    require(
        charges["tables"] == 3 * entries["eligible"]
        and all(
            0 < charges[key] <= charges["tables"]
            for key in ("labels", "storage", "merge", "zero_final_change")
        ),
        charges,
    )
    print(
        "surplus:",
        words,
        "words;",
        totals["eligible"],
        "word/partition cases;",
        charges["tables"],
        "paired accounting checks",
    )


def audit():
    a = outputs(
        "attempt-01",
        "check",
        180,
        "b287451809d26bd8026815bb51d34ef6ca527a3d9bb71f2d63f8a670b9480d6e",
        "82c12d069dce7f15e1f05862215044f72cd4c9c7f2761e8e8e21e77187a8fcbf",
        ("apaper/theory/borrowed-projection.md",),
    )
    b = outputs(
        "rigidity-01",
        "rigidity",
        240,
        "9ffb7c1ff61a864a192e3442da5ca8d63f5b0e65c8f714b5662e80384866483f",
        "9bc2cc5b6f34dcc3992e1f6963da5ef802930ba99e7dc5ca2e66a446e34bd9dd",
    )
    require(len(a) == 137 and len(b) == 15, "record counts")
    for n, order in enumerate(ORDERS):
        c, d = a[n], b[n + 1]
        require(c["control"] == d["n"] == n, n)
        require(c["total"] == d["total"] == order and c["masks"] == order << n, n)
        require(sum(num for slack, num in c["slack"] if slack >= 0) == order, c)
        require(d["words"] >= d["tight"] >= c["slack"][0][1], d)
    require(
        a[5]["invalid"] == 10 and b[0] == dict(cancelled=4, shortest=0, swap_words=2),
        "controls",
    )
    require(
        b[5]
        == dict(
            n=4,
            tight=7377,
            words=51649,
            total=20160,
            nonempty_split=528,
            split=529,
            split_words=1345,
        ),
        b[5],
    )
    for i, label in enumerate(("fourteen/both.out", "nine_data/first/raw.out", *PARTS)):
        row = a[(6, 68)[i] if i < 2 else 128 + i]
        dual = target(row, label)
        if i >= 2:
            require(b[8 + i] == dict(lower=11, part=label, upper=12), label)
            require((row["lower"], row["upper"]) == (11, 12), label)
            continue
        n = 8 + i
        require(row["lower"] == row["upper"] == n + 3, label)
        for j, mask in enumerate(((14, 174), (270, 302))[i]):
            cert = certificate(dual, mask)
            projection = [v & mask for v in dual]
            require(cert["lower"] == n + 3 and cert["q"] == 8, cert)
            require(
                b[6 + 2 * i + j]
                == dict(n=n, mask=mask, projected=projection, labels=cert["tags"]),
                label,
            )
            if j == 0:
                require(row["bounds"]["dual"] == cert, label)
            else:
                require(
                    a[7 + 62 * i]
                    == dict(
                        base=n,
                        columns=mask,
                        dual=dual,
                        projected=projection,
                        tags=cert["tags"],
                    ),
                    label,
                )
    cases = [entry for entry in a if "copies" in entry]
    expected = {(n, k, w) for n in range(8, 16) for k in range(5) for w in (0, 1, 3)}
    for row in cases:
        n, k, w = row["n"], row["copies"], row["b"]
        expected.remove((n, k, w))
        c = (n + 21) // 2
        g = k * (c - 3)
        early = None if k else 0
        require(row["gates"] == [early, early, k * (c + 1) - min(k, w), g, g, g], row)
        require(row["unrestricted"] == g, row)
        require(row["columns_tested"] == (n * k + w) * (4 if k else 6), row)
    require(not expected, expected)
    for row, name in zip(a[-2:], ("first5", "orbit7"), strict=True):
        require(row["comparison"] == name and row["inputs"] == 32, row)
        require(max(d["lower"] for d in row["bounds"].values()) == 7, row)
    totals = tuple(
        sum(row.get(field, 0) for row in a)
        for field in ("masks", "inputs", "columns_tested")
    )
    require(totals == (323931, 8256, 11744), totals)
    print("projection:", totals, "120 combinations; rigidity:", b[5])
    residual({r["target"]: r for r in a if "target" in r})
    surplus()


if __name__ == "__main__":
    audit()
