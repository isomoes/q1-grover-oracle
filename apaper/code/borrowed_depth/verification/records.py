"""Read-only checks for the frozen, single-service experiment records."""

from datetime import datetime
from hashlib import sha256
from pathlib import Path
import re
import tarfile


FILES = ("command", "stdout", "stderr", "resources", "exit", "systemd.log")
BASE = "19764c33fc408c009acd6d61750d634164249dce\n"


def require(test, context):
    if not test:
        raise ValueError(context)


def digest(data):
    return sha256(data).hexdigest()


def snapshot(
    folder, manifest_hash, *, separate=(), historic=(), external=False, linked=()
):
    """Check the pinned list, every archive member and all live inputs in scope.

    Most snapshots list all members in inputs.sha256. Some control snapshots
    instead list the source archive and selected external inputs only.
    """
    manifest = (folder / "inputs.sha256").read_bytes()
    require(digest(manifest) == manifest_hash, folder)
    hashes = {}
    for line in manifest.decode().splitlines():
        h, name = line.split("  ")
        require(name not in hashes and re.fullmatch("[0-9a-f]{64}", h), line)
        hashes[name] = h
    source = folder / "source.tar.gz"
    require(digest(source.read_bytes()) == hashes.pop(str(source)), source)
    for path in [*(folder / name for name in separate), *linked]:
        require(digest(path.read_bytes()) == hashes.pop(str(path)), path)
    seen = set()
    with tarfile.open(source) as archive:
        for member in archive:
            p = Path(member.name)
            require(
                member.isfile()
                and not p.is_absolute()
                and ".." not in p.parts
                and member.name not in seen,
                p,
            )
            data = archive.extractfile(member).read()
            seen.add(member.name)
            if not external:
                require(digest(data) == hashes.pop(member.name), member.name)
            if member.name not in historic:
                require(p.read_bytes() == data, p)
    if external:
        for name, h in hashes.items():
            require(digest(Path(name).read_bytes()) == h, name)
    else:
        require(not hashes, hashes)
    require(seen and set(historic) <= seen, folder)
    if str(folder / "revision") in seen:
        require((folder / "revision").read_text() == BASE, folder)
    return seen


def read_step(path):
    return {key: (path / key).read_text() for key in FILES}


def step(data, seconds, mib, *, rc=0, diagnostic=False, silent=False):
    """Validate actual cgroup settings, execution status and all pressure counters."""
    command = data["command"]
    require(
        command.startswith(f"{seconds} {mib} ") and command.endswith(" \n"), command
    )
    require(data["exit"] == f"{rc}\n", command)
    require(bool(data["stderr"]) == diagnostic, command)
    if silent:
        require(not rc and data["stdout"] == "", command)
    else:
        require(rc or data["stdout"], command)
    lines = data["resources"].splitlines()
    require(len(lines) == 16, command)
    pair = re.fullmatch(r"mem_available_KiB=(\d+) reserve_KiB=(\d+)", lines[0])
    require(pair, lines[0])
    available, reserve = map(int, pair.groups())
    require(available >= reserve + mib * 1024 and reserve >= 4 * 1024**2, command)
    require(
        lines[1:6]
        == [
            f"memory.max={mib * 2**20}",
            f"memory.high={mib * 3 // 4 * 2**20}",
            "memory.swap.max=0",
            "cpu.max=100000 100000",
            "pids.max=128",
        ],
        command,
    )
    dates = []
    for line, key in zip(lines[6:8], ("started", "finished"), strict=True):
        dates.append(datetime.strptime(line, f"{key}=%Y-%m-%dT%H:%M:%SZ"))
    require(0 <= (dates[1] - dates[0]).total_seconds() <= seconds + 1, command)
    require(re.fullmatch(r"memory.peak=[1-9]\d*", lines[8]), command)
    peak = int(lines[8].split("=")[1])
    require(peak <= mib * 3 // 4 * 2**20, command)
    require(
        lines[9:]
        == [
            "low 0",
            "high 0",
            "max 0",
            "oom 0",
            "oom_kill 0",
            "oom_group_kill 0",
            f"command_exit={rc}",
        ],
        command,
    )
    manager = data["systemd.log"].splitlines()
    service = re.fullmatch(
        r"Running as unit: q1-cnot-limited\.service; invocation ID: ([0-9a-f]{32})",
        manager[0],
    )
    result = "exit-code" if rc else "success"
    require(
        service
        and manager[1:3]
        == [
            f"Finished with result: {result}",
            f"Main processes terminated with: code=exited/status={rc}",
        ]
        and manager[-1] == "Memory swap peak: 0B",
        command,
    )
    return dates[0], dates[1], service.group(1), peak


def serial(runs):
    require(runs and len({r[2] for r in runs}) == len(runs), "repeated invocation")
    for previous, current in zip(runs, runs[1:]):
        require(
            previous[1] <= current[0], ("overlap or wrong order", previous, current)
        )
    return max(r[3] for r in runs)
