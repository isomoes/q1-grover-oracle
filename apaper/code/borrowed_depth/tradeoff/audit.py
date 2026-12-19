"""从仓库根只读核查指定各轮。无需导入求解器、生成器或执行归档代码。"""

import json
import re
import tarfile
from hashlib import sha256
from pathlib import Path


ROOT = Path("apaper/result/2026-12-18-borrowed-tradeoff")
CODE = Path("apaper/code/borrowed_depth/tradeoff")
LEAN = Path("apaper/theory/Q1Grover/Tradeoff")
PARTS = {9: 13769, 18: 7378, 21: 9973, 23: 8375, 25: 10265}
SMALL = ["0 1 1 1 1", "1 1 1 1 1", "2 3 6 6 81", "3 7 168 142 2401"]

# 固定各次输入清单本身，以免空清单、遗漏归档成员或同时改写两轮被接受。
INPUTS = {
    "attempt": "9c0c2f1f5962d6adc04bcb4de1f490b24a3ee8d97d48b16c6a9b60dbea56bb9e",
    "screen": "e824d38f66c4664c97ca8a9fe4de381ed64ac15c9bfd861cf3ee2990b9915b03",
    "emit": "4a708b5f7495aa18b4b6befaec5ca9e685e7ffd43847c7db2ce714da68f6fdf7",
    "extend": "d6fd59fdaea0ac96606c6cd44445faf6ae453efaf26ff790672ef173846ffe64",
    "boundary": "027768dfa3f7e3c63ea7dbf43429750defa49b7669dcc8cb498b5383afa4017c",
    "partition": "458c1cd9d1dda2f91130b4ca317daf1dfc19958e945bf1318d763d3560aec0d6",
    "prefix": "f6927aac85ba135d41e1ebce63912238c801e8be4d46c64fc7e98dc9aa624ec1",
    "boundary-02": "9d87be12a4491a49cdbe6334609e75332f04c91902be70bf32465bfa8a460809",
}


def check(ok, context):
    if not ok:
        raise ValueError(f"审计失败：{context}")


def exact(path, expected):
    check(path.read_bytes() == expected, path)


def digest(path, expected):
    check(sha256(path.read_bytes()).hexdigest() == expected, path)


def manifest(path, base, expected):
    digest(path, expected)
    for line in path.read_text().splitlines():
        h, name = line.split()
        digest(base / name, h)


def lines(path):
    raw = path.read_bytes()
    check(raw.endswith(b"\n") and all(raw.splitlines()), path)
    return raw.decode().splitlines()


def records(path):
    return [json.loads(line) for line in lines(path)]


def sources():
    for name, h in INPUTS.items():
        folder = ROOT / (name if name.endswith("-02") else name + "-01")
        manifest(folder / "inputs.sha256", Path("."), h)
        with tarfile.open(folder / "source.tar.gz") as archive:
            for item in archive:
                data = archive.extractfile(item).read()
                # 理论笔记可能继续发展；测前版本以归档为准。
                if item.name == str(CODE / "run.sh"):
                    # 首轮同时启动 32 片。活动入口已改为串行、分组限额。
                    check(
                        sha256(data).hexdigest()
                        == "9ab45c0af25fb4f6be591fad0eff7065a93de976e097260c834b80a57f0f3870",
                        item.name,
                    )
                elif item.name == str(CODE.parent / "verification/limited.sh"):
                    # The current runner also propagates nonzero memory.high.
                    check(
                        sha256(data).hexdigest()
                        == "d707c232c221bea0b8f9b8f2ad4b6b089effdf11d54582fa90f7da3b2b07699f",
                        item.name,
                    )
                elif item.name != "apaper/theory/borrowed-tradeoff.md":
                    exact(Path(item.name), data)


def replay(rows, word, cost):
    """第 x 个比特是输入 x 上的输出。按行方程求期望，另模拟正向与逐门换向。"""
    n = len(rows)
    check(len(word) == 4 and sum(map(len, word)) == cost, word)
    basis = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    state, dual = basis[:], [1 << i for i in range(n)]
    for layer in word:
        free = set(range(n))
        for c, t in layer:
            check(type(c) is type(t) is int and c != t and {c, t} <= free, layer)
            free.difference_update((c, t))
            state[t] ^= state[c]
            dual[c] ^= dual[t]
    for i, mask in enumerate(rows):
        check(type(mask) is int and 0 < mask < 1 << n, rows)
        expected = sum(((mask & x).bit_count() & 1) << x for x in range(1 << n))
        check(state[i] == expected, (rows, word, i))
        for j, d in enumerate(dual):
            check((mask & d).bit_count() % 2 == (i == j), (rows, dual))
    return dual


def shard(path, part):
    items = records(path)
    hit = None
    if part in PARTS:
        *items, hit, stop = items
        serial = PARTS[part]
        check(hit["serial"] == serial and hit["cap"] == 15, path)
        check(stop["part"] == part and stop["complete"] is False, path)
        check((stop["processed"] - 1) * 32 + part == serial, path)
        check([stop["totals"][g][2] for g in ("13", "14", "15")] == [0, 0, 1], path)
        replay(hit["matrix"], hit["pure"], 16)
        check(hit["candidate"] == items[-1]["first"], path)
    last = index = -1
    for row in items:
        check(row["first"] > index and row["serial"] > last, path)
        index, last = row["first"], row["serial"]
    if hit:
        check(last <= hit["serial"], path)
        items.append(hit)
    for row in items:
        check(row["serial"] % 32 == part and row["cap"] in (13, 14, 15), path)
        check(len(row["matrix"]) == 8, path)
        check([l[-1] for l in row["four"]] == [[0, 8], [8, 1]] * 2, path)
        replay(row["matrix"] + [256], row["four"], row["cap"])
    return hit


def attempt():
    base = ROOT / "attempt-01"
    hits = {}
    for run, h in [
        (
            "workspace",
            "9a6a04ff2a821cbca5599b3edd19029117bdb34c7d564961765c4df0e0649150",
        ),
        ("replay", "bd9da80cdaa38e76af40b6a488f20c71a05b253133df9605e008c616366791ab"),
    ]:
        folder = base / run
        exact(base / f"{run}.exit", b"1\n")
        exact(base / f"{run}.log", b"controls passed\n")
        failures = [
            f"failed part-{p:02} (status 124)" for p in range(32) if p not in PARTS
        ]
        check(sorted(lines(base / f"{run}.stderr")) == failures, run)
        names = ["control"] + [f"part-{p:02}" for p in range(32)]
        expected = {f"{s}.{ext}" for s in names for ext in ("exit", "stderr", "jsonl")}
        check({p.name for p in folder.iterdir()} == expected, folder)
        raw = b"".join((folder / f"{s}.jsonl").read_bytes() for s in names)
        check(sha256(raw).hexdigest() == h, folder)
        for p, name in enumerate(names, -1):
            timeout = p >= 0 and p not in PARTS
            exact(folder / f"{name}.exit", b"124\n" if timeout else b"0\n")
            exact(folder / f"{name}.stderr", b"")
            path = folder / f"{name}.jsonl"
            old = (base / "workspace" / path.name).read_bytes()
            if timeout and run == "replay":
                check(
                    path.read_bytes().startswith(old)
                    and len(path.read_bytes()) > len(old),
                    path,
                )
            else:
                exact(path, old)
            if p < 0:
                ok, busy, spare, *small = records(path)
                check(ok == {"controls": "passed"} and busy["pure"] is None, path)
                replay(spare["matrix"], spare["pure"], 12)
                check([r["states"] for r in small] == [1, 1, 6, 142, 13134], path)
                for n, r in enumerate(small):
                    check(
                        n == r["n"]
                        and sum(r["costs"]) == r["states"] == r["below"] + 1,
                        path,
                    )
            else:
                hit = shard(path, p)
                if hit:
                    hits[p] = hit
        print(run, "控制通过，27 超时，5 提前停止，first 行数", raw.count(b'"first":'))
    return hits


def canonical(word):
    return tuple(tuple(sorted(map(tuple, l))) for l in word)


def optimum(result, rows, seed, hist):
    n, g = len(rows), min(hist)
    check(result["rows"] == rows and result["width"] == n, rows)
    # 第一根线空闲，或与其余任一点按两种方向配对。
    prev, count = 1, 1
    for width in range(2, n + 1):
        prev, count = count, count + 2 * (width - 1) * prev
    check(result["pairs"] == count**2, rows)
    check(result["hist"] == {str(k): v for k, v in hist.items()}, rows)
    check(result["minimum"] == g and result["number"] == hist[g], rows)
    words = result["optimal"]
    for w in words:
        replay(rows, w, g)
    unique = set(map(canonical, words))
    check(len(unique) == len(words) == hist[g] and canonical(seed) in unique, rows)


def independent(hits):
    base = ROOT / "independent"
    a, b = base / "attempt-01", base / "replay-01"
    src = base / "source.tar.gz"
    digest(src, "ee3688fb7becd8b5d548e35468537691fa3d21a86919990ed464a8866be9f103")
    with tarfile.open(src) as archive:
        for item in archive:
            data = archive.extractfile(item).read()
            for folder in (a, b):
                exact(folder / item.name, data)
            # Launcher and audit versions are pinned by the archive above.
            if item.name == "solve.py":
                exact(CODE / "independent" / item.name, data)
            elif item.name.endswith(".jsonl"):
                exact(ROOT / "attempt-01/workspace" / item.name, data)
            elif item.name == "protocol.md":
                exact(base / item.name, data)
    outputs = []
    for folder in (a, b):
        exact(folder / "logs/version", b"Python 3.12.3\nLinux x86_64\n")
    for name in [f"{p:02}" for p in PARTS] + ["control"]:
        out = a / f"logs/{name}.out"
        outputs.append(out.read_bytes())
        for folder in (a, b):
            exact(folder / f"logs/{name}.out", out.read_bytes())
            exact(folder / f"logs/{name}.status", b"0\n")
            exact(folder / f"logs/{name}.err", b"")
            start, end = lines(folder / f"logs/{name}.time")
            check(
                start <= end
                and all(
                    re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", s)
                    for s in (start, end)
                ),
                name,
            )
        if name == "control":
            check(lines(out)[10:] == SMALL + ["4 25 20160 13134 390625"], out)
            continue
        p = int(name)
        hit = hits[p]
        plain, borrowed = records(out)
        optimum(plain, hit["matrix"], hit["pure"], {16: 1})
        optimum(
            borrowed,
            hit["matrix"] + [256],
            hit["four"],
            {15: 2 if p in (23, 25) else 1, 16: 3 if p in (18, 23) else 1},
        )
    check(
        sha256(b"".join(outputs)).hexdigest()
        == "efae8aec6dba662a1d487741a4fa8b24afdf43855005f9674d79eebe82622bb7",
        base,
    )
    print("independent：五个固定目标 16 → 15，已重放全部最优表")


def extensions(hits):
    f = ROOT / "fourteen"
    manifest(
        f / "SHA256SUMS",
        f,
        "38729ee0139b0bf61f61a2aad0f04ce5c10b2ea4c05c39ec6fcdddb14f3ccdcc",
    )
    digest(
        f / "audit.out",
        "6b6622a7f3938ca26ae2af0d463b148c868b7bc8a98e0d176ade11777a660a93",
    )
    exact(f / "audit.err", b"")
    for name in (
        "both.py",
        "toolchain.py",
        "audit.py",
        "a1/count.py",
        "a1/run.py",
        "a1/check.py",
        "a1/cut.cpp",
    ):
        exact(f / name, (CODE / "fourteen" / Path(name).name).read_bytes())
    for folder in (f / "a1", f / "replay"):
        for name in ("search.py", "../width.py", "independent/solve.py"):
            exact(folder / Path(name).name, (CODE / name).read_bytes())
        check(json.loads((folder / "control.json").read_text()) == hits[9], folder)
        meta = json.loads((folder / "meta.json").read_text())
        check([s["exit"] for s in meta["steps"]] == [0, 0], folder)
        exact(folder / "search.out", (f / "a1/search.out").read_bytes())
    raw = records(f / "a1/search.out")
    check(
        raw[1] == {"passed": True}
        and raw[-1] == {"complete": True, "counts": [254407, 1, 0, 1416]},
        f,
    )
    hit = raw[5]
    m = hit["matrix"]
    check(replay(m, hit["pure"], 15) == hit["inverseTranspose"], hit)
    replay(m + [256], hit["four"], 14)
    both = lines(f / "both.out")
    check(both[:4] == SMALL, f)
    x, y = map(json.loads, both[4:])
    check(x == raw[6]["independent"], f)
    optimum(x, m, hit["pure"], {15: 1})
    optimum(y, m + [256], hit["four"], {14: 1, 15: 1, 16: 2})
    a, b = x["optimal"][0], y["optimal"][0]
    lifted = [
        [l[:] for l in a],
        [[[9 if i == 8 else i for i in e] for e in l] for l in b],
    ]
    lifted[0][-1].append([7, 8])
    lifted[1][0].append([7, 8])
    d = ROOT / "nine_data/first"
    manifest(
        d / "SHA256SUMS",
        d,
        "d87d9eeda5f4d1631aebaab761307be96c26f96116cd0763a5b9acc89e3516a1",
    )
    for name in ("check.py", "../independent/solve.py"):
        exact(d / Path(name).name, (CODE / "nine_data" / name).read_bytes())
    exact(d / "protocol.md", (d.parent / "protocol.md").read_bytes())
    exact(d / "both.out", (f / "both.out").read_bytes())
    exact(d / "status", b"0\n")
    raw = lines(d / "raw.out")
    check(raw[2:6] == SMALL, d)
    for i, hist in enumerate(({16: 1}, {15: 3, 16: 1, 17: 11, 18: 6})):
        rows = m + [384] + [512] * i
        seed = json.loads(raw[i])
        check(seed["lifted"] == lifted[i] and seed["rows"] == rows, d)
        optimum(json.loads(raw[6 + i]), rows, lifted[i], hist)
    print("fourteen：15 → 14；nine_data：16 → 15，已核对扩展来源")
    return [(m, a), (m, b), (m + [384], lifted[0]), (m + [384], lifted[1])]


def paired(folder, suffix):
    for run in ("workspace", "replay"):
        stem = run + suffix.rsplit(".", 1)[0]
        exact(folder / (stem + ".exit"), b"0\n")
        exact(folder / (stem + ".stderr"), b"")
    path = folder / ("workspace" + suffix)
    exact(folder / ("replay" + suffix), path.read_bytes())
    return path


def screening(hits, extra):
    controls = {}
    sizes = {}
    a = records(paired(ROOT / "screen-01", ".jsonl"))
    check([r["expected"] for r in a[:3]] == [0, 2, 0], "screen controls")
    for r in a[:3]:
        check(r["lower"][-1] == r["expected"], r)
    for r in a[3:]:
        p, n = r["part"], r["n"]
        hit = hits[p]
        rows = hit["matrix"] + [256] * (n - 8)
        dual = replay(rows, hit["pure" if n == 8 else "four"], 24 - n)
        check(r["rows"] == rows and r["dual"] == dual and r["cost"] == 24 - n, r)
        sizes[p] = sizes.get(p, 0) + r["pairs"]
        if p == 18:
            check(r["lower"][2] == 2 * r["cost"], r)
            controls[n] = {
                k: v
                for k, v in r.items()
                if k not in ("part", "n", "rows", "dual", "cost")
            }
    check(min(sizes, key=sizes.get) == 18 and sizes[18] == 732, sizes)
    b = records(paired(ROOT / "extend-01", ".jsonl"))
    for r, n in zip(b[:2], (8, 9), strict=True):
        check(r == dict(controls[n], control=n, code=True), r)
    for i, (r, (m, w)) in enumerate(zip(b[2:], extra, strict=True)):
        n, k = len(m), i % 2
        dual = replay(m + [1 << n] * k, w, 7 + n - k)
        check(
            (r["data"], r["borrow"], r["matrix"], r["word"], r["dual"])
            == (n, k, m, w, dual[:n]),
            r,
        )
        check(r["lower"][1] == 2 * (7 + n - k), r)
    print("screen / extend：分片 18 首尾对合计 732，扩展", [r["pairs"] for r in b[2:]])


def limited(path, limit, *, status=0, high=False, stderr=b""):
    """Check the in-service cgroup counters, including any short-lived children."""
    exact(path / "exit", f"{status}\n".encode())
    exact(path / "stderr", stderr)
    (command,) = lines(path / "command")
    seconds, cap, _ = command.split(maxsplit=2)
    check(int(cap) == limit and 0 < int(seconds) <= 3600, path)
    manager = lines(path / "systemd.log")
    check(manager[0].startswith("Running as unit: q1-cnot-limited.service;"), path)
    result = "success" if status == 0 else "exit-code"
    check(f"Finished with result: {result}" in manager, path)
    data = lines(path / "resources")
    available, reserve = map(
        int,
        re.fullmatch(r"mem_available_KiB=(\d+) reserve_KiB=(\d+)", data[0]).groups(),
    )
    check(available >= reserve + limit * 1024 and reserve >= 4 * 1024**2, path)
    check(
        data[1:6]
        == [
            f"memory.max={limit << 20}",
            f"memory.high={limit * 3 // 4 << 20}",
            "memory.swap.max=0",
            "cpu.max=100000 100000",
            "pids.max=128",
        ],
        path,
    )
    check(data[6].startswith("started=") and data[7].startswith("finished="), path)
    peak = int(data[8].removeprefix("memory.peak="))
    check(data[8] == f"memory.peak={peak}" and 0 < peak <= limit << 20, path)
    check(
        len(data) == 16
        and data[9] == "low 0"
        and data[11:]
        == [
            "max 0",
            "oom 0",
            "oom_kill 0",
            "oom_group_kill 0",
            f"command_exit={status}",
        ],
        path,
    )
    check(data[10] == ("high 491" if high else "high 0"), path)
    return peak


def prefixes():
    p = ROOT / "partition-01"
    limited(p / "guard", 256, stderr=(p / "conflict/systemd.log").read_bytes())
    check(lines(p / "guard/stdout")[-1] == "exclusive", p)
    exact(p / "conflict/exit", b"1\n")
    check(
        not (p / "conflict/resources").exists()
        and "already loaded" in (p / "conflict/systemd.log").read_text(),
        p,
    )
    limited(p / "nonzero", 256, status=19)
    limited(p / "probe8", 4096, high=True)
    check(not (p / "probe9").exists(), p)
    limited(p / "coupled", 512)
    q = ROOT / "prefix-01"
    for base in (p, q):
        for run in ("plan", "replay"):
            limited(base / run, 512)
        exact(base / "replay/stdout", (base / "plan/stdout").read_bytes())
    for run in ("q1-interval", "q1-prefix-a"):
        limited(q / run, 4096)
    digest(
        q / "plan/stdout",
        "f7425f712def88f04c7ba4c7be49f25da66b9bc9f7405e1d488e3fa1402e5fe7",
    )
    raw = records(q / "plan/stdout")
    check(
        [x["total"] for x in raw] == [[1, 1], [3, 8], [3, 9], [275, 1010], [747, 4726]],
        q,
    )
    for n, item in enumerate(raw[3:], 8):
        limited(q / f"generate{n}", 512)
        limited(q / f"probe{n}", 4096)
        exact(q / f"probe{n}/stdout", b"")
        exact(q / f"Start{n}.lean", (q / f"generate{n}/stdout").read_bytes())
        check(
            sorted(item["xs"] + item["ys"]) == sorted(item["zs"]) == list(range(n)), n
        )
        check(list(map(sum, zip(*item["bins"], strict=True))) == item["total"], item)
    return raw[3:]


def recovered(n, original, item):
    root = ROOT / "boundary-02"
    for run in ("workspace", "replay"):
        limited(root / f"{run}-{n}", 512)
    path = root / f"workspace-{n}/stdout"
    digest(
        path,
        {
            8: "1e85e2ada54eda8b27207654d8429e8e04525430e9f11a51197019e0dab4bbad",
            9: "cd72aab489c0787d53c53e30a761cb8a6c3b8ed0102b2a4597a57d00080d32c9",
        }[n],
    )
    exact(root / f"replay-{n}/stdout", path.read_bytes())
    exact(LEAN / f"Boundary{n}.lean", path.read_bytes())
    before, tail = path.read_text().split("private def heads")
    middle, after = tail.split("theorem plain :")
    sizes = item["bins"]
    check(f"starts.length = {len(sizes)} " in middle, path)
    groups = re.findall(r"Intervals\.part starts accept (\d+) (\d+) = true", middle)
    check(len(groups) == {8: 16, 9: 62}[n], path)
    offset = 0
    for start, length in groups:
        count = int(length)
        check(int(start) == offset and 1 <= count <= 24, path)
        check(sum(2 * x + y for x, y in sizes[offset : offset + count]) <= 120, path)
        offset += count
    check(offset == len(sizes), path)
    original_before, original_after = original.split(
        f"theorem all_pairs : dispatch left4 allowed (accepts 0 {n + 7} target) = true := by\n"
        "  decide +kernel\n\ntheorem plain :"
    )
    check(
        before.replace("Tradeoff.Prefix", "Tradeoff.Middle")
        .replace("emit_prefix.py ", "boundary.py ")
        .replace("set_option Elab.async false\n", "")
        == original_before,
        path,
    )
    check(
        after.replace("Prefix.cost_bound (depth := 0)", "cost_bound").replace(
            "filters pairs\n    (xs := heads) (ys := later) (zs := visit)\n"
            "    (by decide +kernel) (by decide +kernel) all_pairs",
            "filters pairs all_pairs",
        )
        == original_after,
        path,
    )
    build = root / f"build-{n}"
    peak = limited(build, 6144)
    log = lines(build / "stdout")
    check(
        len(log) == 2
        and re.fullmatch(
            rf"✔ \[\d+/\d+\] Built Q1Grover\.Tradeoff\.Boundary{n} \([\d.]+s\)", log[0]
        )
        and re.fullmatch(r"Build completed successfully \(\d+ jobs\)\.", log[1]),
        build,
    )
    print(f"Boundary{n}：{len(sizes)} 份局部表，{len(groups)} 批，峰值 {peak} B")


def certificates(hits, extra):
    plans = prefixes()
    for stage, module, hashes in [
        (
            "emit",
            "Register",
            (
                "ec225c11425c86f926d5ff8a453ca686a7d3c88884efd6d8ec081141c48aef54",
                "1fff28be77ddaa14baea412bc63474b9c69706c6989dd64a750bc40fe3a9eea0",
            ),
        ),
        (
            "boundary",
            "Boundary",
            (
                "3db67a41c91b36b8b47982c631f47663006f38f10b51ae49b5af4d243007223b",
                "d759505ef7c650e5a32960b31e0f81047b6e893fcbd575e061d99d8227e4a14c",
            ),
        ),
    ]:
        folder = ROOT / (stage + "-01")
        for n, h in enumerate(hashes, 8):
            path = paired(folder, f"-{n}.lean")
            digest(path, h)
            text = path.read_text()
            if stage == "emit":
                exact(LEAN / f"{module}{n}.lean", path.read_bytes())
                m = hits[18]["matrix"]
                tables = [(n - 8, hits[18]["pure" if n == 8 else "four"])]
                depth, cost = 1, 24 - n
            else:
                recovered(n, text, plans[n - 8])
                (m, plain), (_, borrowed) = extra[2 * (n - 8) : 2 * (n - 7)]
                tables = [(0, plain), (1, borrowed)]
                depth, cost = 0, n + 7
            check(f"(accepts {depth} {cost} target)" in text, path)
            for k, w in tables:
                dual = replay(
                    m + [1 << len(m)] * k, w, cost if stage == "emit" else cost - k
                )
                for label, rows in (("matrix", m), ("dual", dual[: len(m)])):
                    check(
                        f"def {label} : Fin {len(m)} → Nat := rows {str(rows).replace(' ', '')}"
                        in text,
                        path,
                    )
                literal = "\n    ".join(
                    str(list(map(tuple, l))).replace(" ", "") for l in w
                )
                check(
                    f"Table.realize_cost (k := {k}) matrix dual\n    {literal}" in text,
                    path,
                )
        if stage == "boundary":
            exact(
                folder / "build.log",
                "✔ [760/761] Built Q1Grover.Tradeoff.Boundary8 (156s)\n".encode(),
            )
            exact(folder / "build.stderr", b"")
            check(not (folder / "build.exit").exists(), folder)
            print("boundary-01 仍为中断；仅确认 boundary-02 的两份新构建日志")
            continue
        check(
            (folder / "build.exit").is_file(), f"{folder}/build.exit 缺失，构建未确认"
        )
        exact(folder / "build.exit", b"0\n")
        exact(folder / "build.stderr", b"")
        log = lines(folder / "build.log")
        check(
            re.fullmatch(r"Build completed successfully \(\d+ jobs\)\.", log[-1]),
            folder,
        )
        built = [
            re.fullmatch(r"✔ \[\d+/\d+\] Built Q1Grover\.Tradeoff\.(\w+) \(\d+s\)", s)
            for s in log[:-1]
        ]
        check(
            len(built) == 2
            and all(built)
            and {x[1] for x in built} == {module + "8", module + "9"},
            folder,
        )
        print(module, "两宽生成一致，构建日志成功；未运行 Lean 或公理检查")


if __name__ == "__main__":
    sources()
    found = attempt()
    independent(found)
    extended = extensions(found)
    screening(found, extended)
    certificates(found, extended)
