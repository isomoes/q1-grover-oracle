"""Stop a protected build at the first memory event, including during reclaim.

Run *inside* limited.sh. Wait for either the child pidfd or a cgroup v2
file notification. There is no sampling loop or peak estimation here.
"""

import os
from pathlib import Path
import select
import signal
import subprocess
import sys


KEYS = ("high", "max", "oom", "oom_kill", "oom_group_kill")


def clear(text):
    values = dict(line.split() for line in text.splitlines())
    return all(values.get(key) == "0" for key in KEYS)


def monitor(child, events, reader, mask=select.POLLPRI):
    """The child's process group belongs exclusively to this invocation."""
    try:
        fd = os.pidfd_open(child.pid)
        try:
            watch = select.poll()
            watch.register(fd, select.POLLIN)
            watch.register(events, mask)
            ready = dict(watch.poll())
            if events.fileno() in ready or not clear(reader()):
                raise RuntimeError("memory notification or missing counter")
            if not ready.get(fd, 0) & select.POLLIN:
                raise RuntimeError("no child termination event")
        finally:
            os.close(fd)
    except BaseException:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()
        raise
    rc = child.wait()
    return rc if rc >= 0 else 128 - rc


def controls():
    # Do not trigger real reclaim just to test the failure path.
    valid = "".join(f"{key} 0\n" for key in KEYS)
    if not clear(valid):
        raise RuntimeError("rejected a valid sample")
    for key in KEYS:
        for replacement in ("", f"{key} 1\n"):
            if clear(valid.replace(f"{key} 0\n", replacement)):
                raise RuntimeError(("bad sample accepted", key, replacement))
    r, w = os.pipe()
    with os.fdopen(r, "rb") as event, os.fdopen(w, "wb") as notify:
        for code in (0, 19):
            child = subprocess.Popen(
                [sys.executable, "-EB", "-c", f"raise SystemExit({code})"],
                start_new_session=True,
            )
            if monitor(child, event, lambda: valid, select.POLLIN) != code:
                raise RuntimeError("status was not propagated")
        read, write = os.pipe()
        with os.fdopen(read, "rb") as wait, os.fdopen(write, "wb"):
            child = subprocess.Popen(
                [sys.executable, "-EB", "-c", "input()"],
                stdin=wait,
                start_new_session=True,
            )
            notify.write(b"1")
            notify.flush()
            try:
                monitor(child, event, lambda: valid, select.POLLIN)
            except RuntimeError as err:
                if "memory notification" not in str(err) or child.returncode != -9:
                    raise
            else:
                raise RuntimeError("event ignored")
    print(
        "10 bad samples rejected; exits 0 and 19 propagated; simulated event stopped child"
    )


def main(argv):
    (group,) = (
        line[3:]
        for line in Path("/proc/self/cgroup").read_text().splitlines()
        if line.startswith("0::")
    )
    if not group.endswith("/q1-cnot-limited.service") or not argv:
        raise RuntimeError("invoke via limited.sh with a command")
    path = Path("/sys/fs/cgroup" + group) / "memory.events"
    with path.open() as events:

        def read():
            events.seek(0)
            return events.read()

        if not clear(read()):
            raise RuntimeError("unclean initial memory counters")
        if argv == ["--test"]:
            controls()
            return 0
        proc = subprocess.Popen(argv, start_new_session=True)
        return monitor(proc, events, read)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except RuntimeError as err:
        print("sentry:", err, file=sys.stderr)
        sys.exit(125)
