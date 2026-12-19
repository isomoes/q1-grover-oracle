"""Archive a fresh standalone attempt. Never update an old one."""

import platform
import shutil
import subprocess
import sys
from pathlib import Path

src = Path(__file__).resolve().parent
(name,) = sys.argv[1:]
if name not in ("attempt01", "attempt02", "attempt03", "attempt04"):
    raise SystemExit("Expected attempt01 through attempt04")
dest = src.parents[2] / "result" / "2026-12-18-borrowed-penalty" / name
dest.mkdir()
for path in src.glob("*.py"):
    shutil.copyfile(path, dest / path.name)
(dest / "environment").write_text(platform.platform() + "\n" + sys.version + "\n")
for step in ("controls", "enumerate_pairs", "audit"):
    cmd = ["python3", "-B", step + ".py"]
    (dest / (step + ".cmd")).write_text(" ".join(cmd) + "\n")
    with (
        (dest / (step + ".jsonl")).open("wb") as out,
        (dest / (step + ".stderr")).open("wb") as err,
    ):
        try:
            status = subprocess.run(
                cmd, cwd=dest, stdout=out, stderr=err, timeout=120
            ).returncode
        except subprocess.TimeoutExpired:
            status = 124
    (dest / (step + ".exit")).write_text(str(status) + "\n")
    print(step, status)
    if status:
        raise SystemExit(status)
