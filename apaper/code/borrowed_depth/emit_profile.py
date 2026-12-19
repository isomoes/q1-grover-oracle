"""Render one closed Lean witness. The proof checker does not run this script.

Usage: python3 emit_profile.py 8 < profiles.jsonl
The nine-wire proof is handwritten and uses two rounds of the same filter.
"""

import json
import sys


def ints(items):
    return "[" + ",".join(str(int(i)) for i in items) + "]"


def domain(items):
    return "dom [\n  " + ",\n  ".join(map(ints, items)) + "]"


def gates(layer):
    return "[" + ",".join(f"({int(a)},{int(b)})" for a, b in layer) + "]"


def emit(n, record):
    k = {5: 1, 6: 1, 8: 2, 12: 4, 15: 5}[n]
    if record["r"] != k or not record["forced"]:
        raise ValueError("wrong relay count or unverified profile")
    (solution,) = record["solutions"]
    l, r, u, v = solution
    p = [-u[i] - 1 for i in range(k)]
    q = [v[i + k] - 1 for i in range(k)]
    # The 8-wire block needs a second test at a partner of a partner.
    depth = int(n == 8)
    stages = record["rounds"]
    last = len(stages)
    changes = ", ".join(f"(left{i}, right{i})" for i in range(1, last))
    print(f"""import Q1Grover.BorrowedProbeBlock

/-! Certificate emitted by `apaper/code/borrowed_depth/emit_profile.py`.
Only the definitions and kernel reductions below are used by Lean. -/
namespace Q1Grover.Borrowed.Profile{n}
open Probe

def matrix : Fin {n} → Nat := rows {ints(record["rows"])}
def inverseTranspose : Fin {n} → Nat := rows {ints(record["dual"])}
""")
    for i, (left, right) in enumerate(stages, start=1):
        print(f"def left{i} : Domains {n} := {domain(left)}")
        print(f"def right{i} : Domains {n} := {domain(right)}\n")
    print(f"""def cert : Certificate (finish matrix inverseTranspose) {k} where
  first := profile {ints(l)}
  last := profile {ints(r)}
  u := left{last}
  v := right{last}
  changes := [{changes}]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + {k}, by omega⟩
  p i := entry 0 {ints(p)} i.val
  q i := entry 0 {ints(q)} i.val
  depth := {depth}

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block {n} {k} :=
  cert.block verified""")
    for layer in record["borrowed"]:
        print("    " + gates(layer))
    print(f"""    (by decide +kernel)

end Q1Grover.Borrowed.Profile{n}""")


if __name__ == "__main__":
    size = int(sys.argv[1])
    (item,) = (
        line
        for line in map(json.loads, sys.stdin)
        if not line["control"] and line["n"] == size
    )
    emit(size, item)
