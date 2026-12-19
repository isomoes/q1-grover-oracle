"""Check the split certificates, the old failure and the three omitted batches."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import tarfile

from batches import BASE, CONCLUSION, JOIN, OLD, join_control, original, split
from omit import omit
from records import digest, read_step, require, serial, snapshot, step


ROOT = BASE.parent
V = "apaper/code/borrowed_depth/verification/"
THEORY = Path("apaper/theory/Q1Grover")
CONTROL = ROOT / "batches-01"
SECOND = ROOT / "batches-02"
FINAL = ROOT / "batches-03"
NEG = ROOT / "omit-01"
REVISED = ROOT / "omit-02"
SENTRY = "python3 -EB ../code/borrowed_depth/verification/sentry.py "


def sources():
    snapshot(
        CONTROL,
        "b04f4c21b2ced17830c08d6c2e236625657fdf92bd1e8a83bebdab7b5872d289",
        historic=(V + "batches.py",),
        linked=(BASE,),
    )
    snapshot(
        NEG,
        "fc693927c773c734cc2dd33148209e883b629d9c49574e54965d4ad7cef6e7b1",
        historic=(V + "batches.py", V + "omit.py"),
    )
    snapshot(
        REVISED,
        "153f64e1fc4e0612058b1a7c035bdf499014f17ca5400c8e2825a26d2531b44a",
        historic=(V + "batches.py",),
    )
    snapshot(
        SECOND,
        "1c006396d96f672a7c9c09ac01ba0bf2fed29b70ab5556ed2f8c10541956ece7",
        historic=(V + "batches.py",),
    )
    snapshot(FINAL, "e1e465e8fbeddcd172f764027bb4d06cfff52d1e8488d8def6aaa630c80f8a1c")
    with tarfile.open(SECOND / "source.tar.gz") as pack:
        before = (
            pack.extractfile(V + "batches.py")
            .read()
            .replace(b"Bool.and_eq_true_iff.mpr", b"Bool.and_eq_true.mpr")
        )
    for folder in (CONTROL, NEG, REVISED):
        with tarfile.open(folder / "source.tar.gz") as pack:
            require(pack.extractfile(V + "batches.py").read() == before, folder)
    for name, old_hash in OLD.items():
        raw = original(name)
        live = (THEORY / f"{name}.lean").read_bytes()
        require(digest(raw) == old_hash and live == split(name, raw), name)
        fields = [
            line.split(b":=")[0].rstrip()
            for line in raw.splitlines()
            if line.startswith(b"theorem ")
        ]
        require(
            fields
            == [
                line.split(b":=")[0].rstrip()
                for line in live.splitlines()
                if line.startswith(b"theorem ")
            ],
            name,
        )
        total, width = {
            "BorrowedProfile12": (34, 4),
            "BorrowedProfile15": (82, 2),
            "BorrowedPair9": (284, 4),
        }[name]
        parts = re.findall(rb"part front valid (\d+) (\d+) = true", live)
        require(
            [(int(i), int(k)) for i, k in parts]
            == [(i, min(width, total - i)) for i in range(0, total, width)],
            name,
        )
        require(live.count(b"have h := attach b") == len(parts), name)
        if name != "BorrowedPair9":
            n = int(name.removeprefix("BorrowedProfile"))
            require(
                re.findall(rb"part \(sites \(n := \d+\)\) site (\d+) 1 = true", live)
                == [str(i).encode() for i in range(n)]
                and live.count(b"have h := attach f") == n
                and live.count(b"private theorem phase") == 3
                and live.count(JOIN.encode()) == 1,
                name,
            )
        require(live.count(b"set_option Elab.async false") == 1, name)
        print(name, len(parts), "batches; unchanged public statements")


def second_source(name):
    application = (JOIN + "\ntheorem filter_ok" + CONCLUSION).encode()
    old = """
theorem filter_ok : cert.filters = true :=
  Bool.and_eq_true_iff.mpr ⟨phase1,Bool.and_eq_true_iff.mpr ⟨phase2,phase3⟩⟩
"""
    return split(name, original(name)).replace(application, old.encode())


def inspect(folder, kind, name, seconds, mib, code, data):
    record = read_step(folder / f"{kind}-{name}")
    expected = f"{seconds} {mib} {SENTRY}lake env lean -j1 "
    command = record["command"]
    require(
        command.startswith(expected) and command.endswith(f"/{name}.lean \n"), command
    )
    path = command[len(expected) : -2]
    manifest = folder / (
        kind + ".sha256" if kind in ("join", "full") else "generated.sha256"
    )
    hashes = manifest.read_text().splitlines()
    require(f"{digest(data)}  {path}" in hashes, (folder, name))
    if folder in (SECOND, FINAL):
        replay = Path(path).with_name(f"replay-{name}.lean")
        require(
            f"{digest(data)}  {replay}" in hashes
            and len(hashes) == (4 if kind == "join" else 6),
            name,
        )
    else:
        require(len(hashes) == (1 if kind == "full" else 3), name)
    if code:
        text = record["stdout"]
        require(
            text.startswith(path + ":")
            and text.count("error") == (2 if folder == SECOND else 1),
            name,
        )
        if folder == SECOND:
            require(
                digest(text.encode())
                == "70af1e4cfe236aae7e5bf575b82f3763c43233492a95a432f1e3f65cfdbea2f2"
                and "maximum recursion depth has been reached" in text
                and "Unknown identifier `filter_ok`" in text,
                name,
            )
        elif folder == CONTROL:
            require("Unknown constant `Bool.and_eq_true.mpr`" in text, name)
        elif folder == NEG and name == "BorrowedPair9":
            require("maximum recursion depth has been reached" in text, name)
        else:
            width = 2 if name == "BorrowedProfile15" else 4
            require(
                "Application type mismatch" in text
                and f"List.drop {width * 2} front" in text
                and f"List.drop (0 + {width}) front" in text
                and text.endswith("  attach b000 h\n"),
                name,
            )
    return step(record, seconds, mib, rc=code, silent=not code)


def audit():
    sources()
    test = read_step(CONTROL / "controls")
    require(test["command"] == f"30 256 python3 -EB {V}sentry.py --test \n", CONTROL)
    require(
        test["stdout"]
        == "10 bad samples rejected; exits 0 and 19 propagated; simulated event stopped child\n",
        "memory controls",
    )
    runs = [step(test, 30, 256)]
    for name in OLD:
        runs.append(
            inspect(
                CONTROL, "probe", name, 240, 4096, 0, split(name, original(name), True)
            )
        )
    for folder in (NEG, REVISED):
        for name in OLD:
            text = StringIO()
            with redirect_stdout(text):
                omit(name)
            raw = text.getvalue()
            if folder == NEG:
                raw = re.sub(r"set_option maxRecDepth \d+\n", "", raw)
            runs.append(inspect(folder, "omit", name, 60, 1024, 1, raw.encode()))
    name = "BorrowedProfile12"
    prior = second_source(name).replace(
        b"Bool.and_eq_true_iff.mpr", b"Bool.and_eq_true.mpr"
    )
    runs.append(inspect(CONTROL, "full", name, 1200, 4096, 1, prior))
    require(len(list(CONTROL.glob("full-*"))) == 1, "continued past failure")
    for i, name in enumerate(("BorrowedProfile12", "BorrowedProfile15")):
        runs.append(inspect(SECOND, "full", name, 1200, 4096, i, second_source(name)))
    require(len(list(SECOND.glob("full-*"))) == 2, "continued past second failure")
    for name in ("BorrowedProfile12", "BorrowedProfile15"):
        runs.append(inspect(FINAL, "join", name, 60, 1024, 0, join_control(name)))
    for name in OLD:
        runs.append(
            inspect(FINAL, "full", name, 1200, 4096, 0, split(name, original(name)))
        )
    print(
        "controls, probes, omitted intervals, split certificates:",
        len(runs),
        "steps; peak",
        serial(runs),
        "bytes",
    )
    return runs


if __name__ == "__main__":
    audit()
