"""Read-only checks for the 2026-12-18 audit. Run from the repository root.

This checks the recorded sources, imports, guard messages and process statuses.
Use the Lean build and reproduce.sh to recompute the results themselves.
"""

from hashlib import sha256
import json
from pathlib import Path
import tarfile

if __package__:
    from .verification.batches import OLD, split
else:
    from verification.batches import OLD, split


AUDIT = Path("apaper/result/2026-12-18-borrowed-audit")
CAP = AUDIT.with_name("2026-12-18-borrowed-cap")
THEORY = Path("apaper/theory")
CODE = Path("apaper/code/borrowed_depth")
ENTRY = "Q1GroverTest.Borrowed"


def record(study):
    return AUDIT.with_name(f"2026-12-18-borrowed-{study}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def contents(archive):
    """Read regular files by name; never unpack or execute archived code."""
    result = {}
    with tarfile.open(archive, "r:gz") as pack:
        for item in pack:
            require(item.isfile() and item.name not in result, (archive, item.name))
            result[item.name] = pack.extractfile(item).read()
    return result


def live(path, archived):
    """Only the pinned generated proofs may have their kernel checks split."""
    if path.parent == THEORY / "Q1Grover" and path.stem in OLD:
        return split(path.stem, archived)
    return archived


def snapshot(archive, expected):
    data = contents(archive)
    delta = data.keys() ^ {str(path) for path in expected}
    require(not delta, (archive, "file list", sorted(delta)))
    for path in expected:
        frozen = data[str(path)]
        if (
            path == CODE / "reproduce.sh"
            and archive == AUDIT / "replay-03-source.tar.gz"
        ):
            # The historical launcher replays *only* in the frozen checkout.
            require(
                sha256(frozen).hexdigest()
                == "4384d330f7fff26ca74eeaf5cfae5f5d19b3d00afc0a2a06e2f43cd9a7f50f2a",
                path,
            )
            require(
                sha256(path.read_bytes()).hexdigest()
                == "93e865086140fc01ee5897cce92c26b30e73ef839831afb66138eeac23671e9b",
                path,
            )
            require(
                sha256((CODE / "verification/derive.py").read_bytes()).hexdigest()
                == "762098833ab210593f2df965e01fe124df57ed46c1ffba25185f160a9e5f1974",
                path,
            )
        else:
            require(live(path, frozen) == path.read_bytes(), (archive, path))


def sources():
    lean = set(THEORY.glob("Q1Grover*/Borrowed*.lean"))
    config = {
        THEORY / x for x in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
    }
    snapshot(AUDIT / "lean-source.tar.gz", lean | config)
    # These two checks postdate the replay and have separate checksums.
    scripts = (set(CODE.glob("*.py")) | set(CODE.glob("*.sh"))) - {
        CODE / "check_audit.py",
        CODE / "check_five.py",
    }
    generated = {
        THEORY / "Q1Grover" / f"Borrowed{x}.lean"
        for x in (
            "Profile5",
            "Profile6",
            "Profile8",
            "Profile12",
            "Profile15",
            "Pair8",
            "Pair9",
        )
    }
    protocol = {AUDIT / "protocol.md", AUDIT / "validation-protocol.md"}
    snapshot(
        AUDIT / "replay-03-source.tar.gz",
        scripts
        | generated
        | protocol
        | {
            Path("apaper/code/path_cx/requirements.txt"),
        },
    )
    earlier = contents(AUDIT / "replay-source.tar.gz")
    for number, count, changed in (
        (2, 44, {"reproduce.sh", "protocol.md"}),
        (3, 46, {"cap.py", "check_cap.py", "reproduce.sh"}),
    ):
        newer = contents(AUDIT / f"replay-{number:02d}-source.tar.gz")
        require(len(newer) == count and earlier.keys() < newer.keys(), number)
        delta = {Path(k).name for k, v in earlier.items() if newer[k] != v}
        require(delta == changed, (number, delta))
        earlier = newer
    print(
        f"Verified: {len(lean)} Lean modules, {len(scripts)} replay sources, "
        f"{len(generated)} generated certificates ({len(OLD)} batched)"
    )
    return {f"{p.parent.name}.{p.stem}": p for p in lean}, {p.name for p in generated}


def build(modules):
    pending, reached = [ENTRY], set()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        for line in modules[name].read_text().splitlines():
            if line.startswith("import Q1Grover"):
                pending.append(line.split()[1])
    require(
        reached == modules.keys(), ("outside import closure", modules.keys() - reached)
    )
    log = (AUDIT / "lean-01.log").read_text().splitlines()
    require((AUDIT / "lean-01.exit").read_text() == "0\n", "Lean exit status")
    require(log[-1] == "Build completed successfully (840 jobs).", "Lean completion")
    built = set()
    for line in log[:-1]:
        mark, job, action, name, _ = line.split(maxsplit=4)
        require(mark == "✔" and job.endswith("/840]") and action == "Built", line)
        require(name not in built, ("duplicate module", name))
        built.add(name)
    require(built == reached and len(built) == 154, ("build differs", built ^ reached))
    for label, jobs in (("cap-guard-02", 840), ("workspace-01", 924)):
        require((AUDIT / f"{label}.exit").read_text() == "0\n", label)
        require(
            (AUDIT / f"{label}.log")
            .read_text()
            .endswith(f"Build completed successfully ({jobs} jobs).\n"),
            label,
        )
    # The first build failed on an overestimated axiom list, not a proof.
    first = contents(AUDIT / "cap-guard-first.tar.gz")
    test = str(modules["Q1GroverTest.BorrowedCap"])
    old = b"'Q1Grover.Borrowed.capWidth_le' depends on axioms: [propext, Classical.choice, Quot.sound]"
    actual = old.replace(b"Classical.choice, ", b"")
    log = (AUDIT / "cap-guard-first.log").read_bytes()
    require(old in log and actual in log and b"error: build failed" in log, test)
    require(first[test].count(old) == 1, test)
    first[test] = first[test].replace(old, actual)
    require(first == contents(AUDIT / "lean-source.tar.gz"), "other guard changes")
    print(f"{ENTRY}: {len(built)} local modules in closure and clean build")


def guards(modules):
    # These sources use one import and one #print per line. The Lean build
    # checks the actual messages; this scan checks coverage and duplication.
    names = set()
    counts = {
        "depends on axioms: [propext, Classical.choice, Quot.sound]": 0,
        "depends on axioms: [propext, Quot.sound]": 0,
        "depends on axioms: [propext]": 0,
        "does not depend on any axioms": 0,
    }
    for path in modules.values():
        text = path.read_text()
        words = "".join(c if c.isalnum() or c == "_" else " " for c in text)
        forbidden = {"sorry", "admit", "axiom", "native_decide"} & set(words.split())
        require(not forbidden, (path, forbidden))
        lines = text.splitlines()
        require(lines.count("#guard_msgs in") == text.count("#print axioms "), path)
        for index, line in enumerate(lines):
            if line != "#guard_msgs in":
                continue
            prefix, name, claim = lines[index - 1].split("'")
            require(prefix == "/-- info: " and claim.endswith(" -/"), (path, name))
            printed = lines[index + 1].split()
            require(
                len(printed) == 3 and printed[:2] == ["#print", "axioms"], (path, name)
            )
            require(("." + name).endswith("." + printed[2]), (path, printed))
            require(name not in names, ("duplicate guard", name))
            names.add(name)
            counts[claim[1:-3]] += 1
    require(list(counts.values()) == [274, 7, 10, 6], counts)
    print(f"{len(names)} distinct guarded declarations")
    for claim, count in counts.items():
        print(f"  {count} {claim}")


def original_outputs(certificates):
    """Name in a fresh replay -> reference bytes from the individual studies."""
    refs = {f: THEORY / "Q1Grover" / f for f in certificates}
    for study, names in {
        "depth": "search census coherent",
        "blocks": "blocks dual",
        "width": "six six-resynthesis nine",
        "certificate": "propagate refine",
        "larger": "control fifteen shift",
        "profile": "profiles",
        "spectrum": "retry extra repair spread",
        "pair": "pair ports regional-control regional-both revisit-02 multipath coupled",
    }.items():
        for name in names.split():
            refs[name + ".jsonl"] = record(study) / (name + ".jsonl")
    refs["nine.log"] = record("nine") / "run.log"
    for step in ("run1", "run2", "run3"):
        refs[step + ".jsonl"] = record("small") / step / "raw.jsonl"
    refs["rewrite.jsonl"] = record("rewrite") / "attempt-01/rewrite.jsonl"
    refs["tighten-first.jsonl"] = record("tighten") / "attempt-01/control.jsonl"
    for study, folder, names in (
        ("tighten", "attempt-02", "control six residue"),
        ("budget", "attempt-01", "control moves blocks"),
        ("sparse", "", "one two"),
        ("cap", "attempt-03", "control containers family sparse contacts boundary"),
    ):
        for name in names.split():
            refs[f"{study}-{name}.jsonl"] = record(study) / folder / (name + ".jsonl")
    legacy = contents(AUDIT / "lean-source.tar.gz")
    return {
        name: sha256(
            legacy[str(path)] if name in certificates else path.read_bytes()
        ).hexdigest()
        for name, path in refs.items()
    }


def replays(certificates):
    failed = {
        "census": "census-first",
        "twelve": "twelve",
        "spectrum": "spectrum-first",
        "tighten": "tighten-first",
    }
    references = original_outputs(certificates)
    previous = set()
    for number, count in enumerate((32, 51, 52), 1):
        label = f"replay-{number:02d}"
        log = (AUDIT / f"{label}.log").read_text().splitlines()
        require(log[-1] == "completed", (label, "completion"))
        if number > 1:  # Only per-command statuses were saved for the first run.
            require((AUDIT / f"{label}.exit").read_text() == "0\n", label)
        outputs = {
            line.removeprefix("identical ")
            for line in log
            if line.startswith("identical ")
        }
        expected = {f"expected failure {name}" for name in failed}
        require(len(log) == count + len(expected) + 1 and expected <= set(log), label)
        require(
            len(outputs) == count and previous < outputs, (label, outputs ^ previous)
        )
        if number == 3:
            require(outputs - previous == {"cap-containers.jsonl"}, label)
            require(outputs == references.keys(), (label, outputs ^ references.keys()))
        manifest = (AUDIT / f"{label}-output.sha256").read_text().splitlines()
        expected_hashes = {f"{references[name]}  {name}" for name in outputs}
        require(len(manifest) == count and set(manifest) == expected_hashes, label)
        files = {x for x in outputs if x.endswith(".lean")}
        require(
            files == {x for x in certificates if number > 1 or "Profile" in x}, files
        )
        statuses = {f"{name}.exit": b"1\n" for name in failed.values()}
        for name in outputs:
            statuses[f"{name}.exit"] = b"0\n"
            statuses[f"{name}.stderr"] = b""
        require(
            contents(AUDIT / f"{label}-status.tar.gz") == statuses, (label, "status")
        )
        print(
            f"{label}: {count} identical, {len(files)} certificates, {len(failed)} expected failures"
        )
        previous = outputs


def failures():
    def normalized(raw):
        marker = b"apaper/code/borrowed_depth/"
        lines = raw.splitlines(keepends=True)
        return [
            b'  File "' + marker + line.rsplit(marker, 1)[1]
            if line.startswith(b'  File "') and marker in line
            else line
            for line in lines
        ]

    data = contents(AUDIT / "replay-03-failures.tar.gz")
    for name, original in {
        "census-first.log": record("depth") / "census-attempt1.log",
        "twelve.log": record("larger") / "twelve.jsonl",
        "tighten-first.log": record("tighten") / "attempt-01/six.stderr",
    }.items():
        raw = data.pop(name)
        require(b"ValueError:" in raw, name)
        require(normalized(raw) == normalized(original.read_bytes()), name)
    raw = data.pop("spectrum-first.log")
    prefix, marker, trace = raw.partition(b"Traceback (most recent call last):")
    require(marker and trace.endswith(b"KeyError: 2\n"), "spectrum-first.log")
    require(prefix == (record("spectrum") / "search.jsonl").read_bytes(), "spectrum")
    require(not data, data.keys())
    lines = (record("pair") / "revisit-02.jsonl").read_bytes().splitlines(keepends=True)
    timed_out = (record("pair") / "revisit.jsonl").read_bytes()
    require(len(lines) >= 7 and timed_out == lines[0] + b"".join(lines[2:7]), "revisit")
    print("Four failure logs and six lines from the timed-out search match")


def five():
    depth = record("depth")
    first = depth / "canonical-01"
    snapshot(
        first / "source.tar.gz",
        {CODE / "check_five.py", depth / "canonical-protocol.md"},
    )
    rows = (first / "tables.jsonl").read_bytes()
    for folder in (first, depth / "canonical-02"):
        require((folder / "exit").read_text() == "0\n", folder)
        require(not (folder / "stderr").read_bytes(), folder)
        require((folder / "tables.jsonl").read_bytes() == rows, folder)
    records = [json.loads(line) for line in rows.splitlines()]
    shapes, classes = records[1:257], records[257:-1]
    require([r["shape"] for r in shapes] == list(range(256)), "shape codes")
    require([r["orbit"] for r in classes] == list(range(1, 17)), "orbits")
    gains = [r["shape"] for r in shapes if r["data_four"] is None]
    require(gains == sorted(c for r in classes for c in r["shapes"]), "shape coverage")
    require(all(r["per_map"] == r["projections"] for r in classes), "projections")
    singles, doubles = [
        sum(r["maps"] for r in classes if r["per_map"] == k) for k in (1, 2)
    ]
    require((singles, doubles) == (6240, 480), "schedule multiplicities")
    require(
        singles + doubles == records[-1]["maps"] == sum(r["maps"] for r in classes),
        "maps",
    )
    require(
        singles + 2 * doubles == records[-1]["schedules"] == 240 * len(gains),
        "schedules",
    )
    print("Five-wire follow-up: 30 of 256 shapes, 7200 schedules, 6720 maps")


def controls():
    for phase, statuses in (("before", [0, 1, 0, 0, 1]), ("after", [0, 1, 1, 2, 2])):
        prefix = f"trace-{phase}"
        trials = ("same", "mismatch", "blank", "missing", "one_missing")
        expected = [f"{k} {v}" for k, v in zip(trials, statuses)]
        require((AUDIT / f"{prefix}.log").read_text().splitlines() == expected, prefix)
        code = "1\n" if phase == "before" else "0\n"
        require((AUDIT / f"{prefix}.exit").read_text() == code, prefix)
        folder = CAP / ("validation-before" if phase == "before" else "attempt-03")
        require((folder / "containers.exit").read_text() == code, folder)
        data = json.loads((folder / "containers.jsonl").read_bytes())
        result = ["ValueError"] * 3
        if phase == "before":
            result[:2] = ["accepted", "RuntimeError"]
        require(
            data == {"valid": 8, "outcomes": {"FakeList": result, "FakeTuple": result}},
            folder,
        )
    modes = {"control", "family", "sparse", "contacts"}
    previous = {}
    for number, additions in enumerate((set(), {"boundary"}, {"containers"}), 1):
        modes.update(additions)
        folder = CAP / f"attempt-{number:02d}"
        require({p.stem for p in folder.glob("*.jsonl")} == modes, folder)
        for mode in modes:
            require((folder / f"{mode}.exit").read_text() == "0\n", folder / mode)
            require(not (folder / f"{mode}.stderr").read_bytes(), folder / mode)
            output = (folder / f"{mode}.jsonl").read_bytes()
            require(
                output and previous.setdefault(mode, output) == output, folder / mode
            )
    print("Recorded trace and container controls: failure before, pass after")


if __name__ == "__main__":
    modules, certificates = sources()
    build(modules)
    guards(modules)
    replays(certificates)
    failures()
    controls()
    five()
