"""Turn a successful two-relay profile into a checked cost certificate.

Usage: python3 emit_pair.py CASE < revisit.jsonl
The case index identifies the instance, not a trusted lower bound.
"""

import json
import sys

from emit_profile import domain, gates, ints


def emit(record):
    if record["status"] != "candidate":
        raise ValueError("expected a complete single-profile certificate")
    n = record["n"]
    stages = record["rounds"]
    last = len(stages)
    changes = ", ".join(f"(left{i}, right{i})" for i in range(1, last))
    cost = sum(map(len, record["borrowed"]))
    print(f"""import Q1Grover.BorrowedTableCost

/-! Two-relay cost certificate emitted by `apaper/code/borrowed_depth/emit_pair.py`.
Neither the search nor the emitter is part of the proof checker. -/
namespace Q1Grover.Borrowed.Pair{n}
open Probe

def matrix : Fin {n} → Nat := rows {ints(record["rows"])}
def inverseTranspose : Fin {n} → Nat := rows {ints(record["dual"])}
""")
    for i, (left, right) in enumerate(stages, 1):
        print(f"def left{i} : Domains {n} := {domain(left)}")
        print(f"def right{i} : Domains {n} := {domain(right)}\n")
    print(f"""def cert : Certificate (finish matrix inverseTranspose) 2 where
  first := profile {ints(record["first"])}
  last := profile {ints(record["last"])}
  u := left{last}
  v := right{last}
  changes := [{changes}]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 2, by omega⟩
  p i := entry 0 {ints(record["p"])} i.val
  q i := entry 0 {ints(record["q"])} i.val
  depth := {int(record["depth"])}

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.CostBlock {n} 2 {cost} :=
  cert.costBlock verified""")
    for layer in record["borrowed"]:
        print("    " + gates(layer))
    print(f"""    (by decide +kernel)

end Q1Grover.Borrowed.Pair{n}""")


if __name__ == "__main__":
    case = int(sys.argv[1])
    (candidate,) = (
        r["certificate"]
        for r in map(json.loads, sys.stdin)
        if r.get("case") == case and "certificate" in r
    )
    emit(candidate)
