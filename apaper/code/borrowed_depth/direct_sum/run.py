"""Create one exclusive attempt, preserving even partial trial output."""

import hashlib
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parents[3]
RECORD = ROOT / "apaper/result/2026-12-18-borrowed-direct-sum"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(name):
    if not re.fullmatch(r"attempt-[0-9]{2}", name):
        raise ValueError(name)
    dest = RECORD / name
    dest.mkdir()
    stages = [
        (copy, mode, limit)
        for copy in ("primary", "replay")
        for mode, limit in (("controls", 30), ("census", 180))
    ]
    jobs = [
        dict(
            cwd=copy,
            command=[sys.executable, "-B", "test_factor.py", mode],
            timeout=limit,
            status="not_run",
        )
        for copy, mode, limit in stages
    ]
    report = dict(
        python=sys.version,
        platform=platform.platform(),
        jobs=jobs,
        command=f"python3 -B {SOURCE.relative_to(ROOT)}/run.py {name}",
        started=time.time(),
        status="failed",
    )
    try:
        report["revision"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip()
        shutil.copyfile(RECORD / "protocol.md", dest / "protocol.md")
        for copy in ("primary", "replay"):
            path = dest / copy
            path.mkdir()
            for script in SOURCE.glob("*.py"):
                shutil.copyfile(script, path / script.name)
        report["inputs"] = {
            str(p.relative_to(dest)): digest(p) for p in dest.rglob("*") if p.is_file()
        }
        for job in jobs:
            path = dest / job["cwd"]
            mode = job["command"][-1]
            out = path / (mode + ".jsonl")
            start = time.monotonic()
            with (
                out.open("xb") as stdout,
                (path / (mode + ".err")).open("xb") as stderr,
            ):
                try:
                    code = subprocess.run(
                        job["command"],
                        cwd=path,
                        timeout=job["timeout"],
                        stdout=stdout,
                        stderr=stderr,
                    ).returncode
                except subprocess.TimeoutExpired:
                    job.update(status="timeout", elapsed=time.monotonic() - start)
                    return 1
            job.update(exit=code, elapsed=time.monotonic() - start, status="failed")
            if code or (path / (mode + ".err")).stat().st_size:
                return 1
            if job["cwd"] == "replay" and digest(out) != digest(
                dest / "primary" / out.name
            ):
                job["status"] = "mismatch"
                return 1
            job["status"] = "passed"
        report["status"] = "passed"
        return 0
    except Exception as exc:
        report["exception"] = repr(exc)
        raise
    finally:
        report["finished"] = time.time()
        report["files"] = {
            str(p.relative_to(dest)): digest(p) for p in dest.rglob("*") if p.is_file()
        }
        (dest / "status.json").write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n"
        )
        print(name, report["status"])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
