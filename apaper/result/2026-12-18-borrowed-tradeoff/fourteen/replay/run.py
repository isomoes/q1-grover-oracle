"""Freeze, compile and execute in a fresh attempt directory."""

from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import time

root = Path("apaper/result/2026-12-18-borrowed-tradeoff/fourteen").resolve()
here = Path(__file__).resolve().parent
assert Path(sys.argv[1]).name == sys.argv[1]
out = root / sys.argv[1]
out.mkdir()
start = time.monotonic()
os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
resource.setrlimit(resource.RLIMIT_AS, (2_500_000_000, 2_500_000_000))
for k in ("TMPDIR", "ZIG_LOCAL_CACHE_DIR", "ZIG_GLOBAL_CACHE_DIR"):
    os.environ[k] = str(root / "cache")
(root / "cache").mkdir(exist_ok=True)
files = [here / "run.py", here / "check.py", here / "cut.cpp"]
if (here / "control.json").exists():
    files += [
        here / k
        for k in ("control.json", "protocol.md", "search.py", "width.py", "solve.py")
    ]
else:
    files += [
        root / "protocol.md",
        here.parent / "search.py",
        here.parents[1] / "width.py",
        here.parent / "independent/solve.py",
    ]
    src = root.parent / "attempt-01/workspace/part-09.jsonl"
    (line,) = [x for x in src.read_bytes().splitlines() if "candidate" in json.loads(x)]
    (out / "control.json").write_bytes(line + b"\n")
for src in files:
    shutil.copyfile(src, out / src.name)
meta = dict(
    python=sys.version,
    revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    sources={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in out.iterdir()},
    steps=[],
)
for name, cmd in [
    (
        "build",
        ["../compiler/ziglang/zig", "cc", "-std=c++17", "-O3", "cut.cpp", "-o", "cut"],
    ),
    ("search", ["python3", "-B", "check.py"]),
]:
    with (
        (out / (name + ".out")).open("wb") as log,
        (out / (name + ".err")).open("wb") as err,
    ):
        cmd = ["timeout", str(max(1, int(2690 - (time.monotonic() - start)))), *cmd]
        rc = subprocess.run(cmd, cwd=out, stdout=log, stderr=err).returncode
    meta["steps"].append(dict(cmd=cmd, exit=rc, elapsed=time.monotonic() - start))
    (out / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(meta["steps"][-1], flush=True)
    if rc:
        break
(out / "cut").unlink(missing_ok=True)
sys.exit(rc)
