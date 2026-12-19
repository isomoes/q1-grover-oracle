"""Check a historical generator output and its live, batched Lean counterpart."""

from pathlib import Path
import sys

from batches import split


if __name__ == "__main__":
    raw, current = map(Path, sys.argv[1:])
    if (
        raw.name != current.name
        or split(raw.stem, raw.read_bytes()) != current.read_bytes()
    ):
        raise SystemExit(f"certificate mismatch: {raw.name}")
