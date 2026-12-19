"""Extract the pinned local compiler from the downloaded wheel."""

import hashlib
from pathlib import Path
import zipfile

wheel = Path("zig.whl")
expected = "3ce0c9f16547e5d61b32e0d226926e9a2552ef4b91fccf7ab5ea1a623a77824b"
if hashlib.sha256(wheel.read_bytes()).hexdigest() != expected:
    raise ValueError("compiler checksum mismatch")
with zipfile.ZipFile(wheel) as archive:
    archive.extractall("compiler")
Path("compiler/ziglang/zig").chmod(0o755)
