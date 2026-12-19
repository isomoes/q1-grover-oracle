"""Generate the multi-profile certificate for the nine-wire, 19-gate block."""

import json
import sys

from emit_profile import domain, gates, ints
from refine import pairs_at
from width import unit


def render(record):
    n = record["n"]
    if n != 9 or record["case"] != 2:
        raise ValueError("expected case 2")
    stages = record["rounds"]
    last = len(stages)
    changes = ", ".join(f"(left{i}, right{i})" for i in range(1, last))
    start = list(zip(unit(n), unit(n)))
    end = list(zip(record["rows"], record["dual"]))
    pairs = [sorted(pairs_at(start, end, i, *stages[-1])) for i in range(n)]
    print(f"""import Q1Grover.BorrowedPairFilter
import Q1Grover.BorrowedMultiPath

/-! Nine data wires, two indispensable relays and nineteen gates.
Emitted by `apaper/code/borrowed_depth/emit_multi.py`. -/
namespace Q1Grover.Borrowed.Pair9
open Probe

def matrix : Fin 9 → Nat := rows {ints(record["rows"])}
def inverseTranspose : Fin 9 → Nat := rows {ints(record["dual"])}
def target := finish matrix inverseTranspose
""")
    for i, (left, right) in enumerate(stages, 1):
        print(f"def left{i} : Domains 9 := {domain(left)}")
        print(f"def right{i} : Domains 9 := {domain(right)}\n")
    rendered = []
    for allowed in pairs:
        chunks = [
            ",".join(f"({s},{t})" for s, t in allowed[j : j + 10])
            for j in range(0, len(allowed), 10)
        ]
        rendered.append("[" + ",\n   ".join(chunks) + "]")
    print("def allowed : Options 9 := options [\n  " + ",\n  ".join(rendered) + "]")
    print(f"""
def paths : Paths 9 2 where
  x t := ⟨t.val, by omega⟩
  y t := ⟨t.val + 2, by omega⟩
  p t := ⟨t.val + 4, by omega⟩
  q t := ⟨5 - t.val, by omega⟩
  i := 1
  j := 3
  a := 4
  depth := 1

set_option maxHeartbeats 120000000
set_option maxRecDepth 8192

theorem filters : rounds target left{last} right{last} initial initial
    [{changes}] = true := by decide +kernel

theorem compatible : checkOptions target left{last} right{last} allowed = true := by
  decide +kernel

theorem all_pairs : dispatch left{last} allowed (paths.accept target) = true := by
  decide +kernel

theorem distinct : ∀ i j, paths.x i = paths.x j → i = j := by decide +kernel

theorem block : Combine.CostBlock 9 2 19 :=
  paths.costBlock (m := matrix) (d := inverseTranspose)
    (fun i j => distinct i j)
    (fun obs => dispatch_of compatible all_pairs obs (fits_of filters obs))""")
    for layer in record["borrowed"]:
        print("    " + gates(layer))
    print("""    (by decide +kernel)

end Q1Grover.Borrowed.Pair9""")


if __name__ == "__main__":
    (sample,) = (r for r in map(json.loads, sys.stdin) if r["case"] == 2)
    render(sample)
