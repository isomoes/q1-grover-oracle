import Q1Grover.BorrowedProbeBlock

/-! Certificate emitted by `apaper/code/borrowed_depth/emit_profile.py`.
Only the definitions and kernel reductions below are used by Lean. -/
namespace Q1Grover.Borrowed.Profile6
open Probe

def matrix : Fin 6 → Nat := rows [21,31,5,59,20,39]
def inverseTranspose : Fin 6 → Nat := rows [55,34,52,42,47,10]

def left1 : Domains 6 := dom [
  [-6,-5,-4,-3,-2,0,3,4],
  [-6,0,1,3,4,5],
  [-6,-5,-4,-2,0,1,2,4],
  [-6,-5,-3,-2,-1,0,1,2,3,5,6],
  [-6,-4,-2,-1,0,1,3,6],
  [-4,-2,0,1,2,3,4,5]]
def right1 : Domains 6 := dom [
  [-6,-4,-3,-2,0,5],
  [-4,-3,0,1,3,4,5,6],
  [-6,-5,-4,-2,-1,0,1,2,4,5,6],
  [-3,-2,-1,0,1,3,5,6],
  [-6,-4,-3,-2,-1,0,1,3],
  [-5,-4,-2,0,1,2,3,5]]

def left2 : Domains 6 := dom [
  [-6,-5,-4,-3,-2,0,4],
  [-6,0,1,3,4,5],
  [-6,-5,-4,-2,0,1,4],
  [-6,-3,-2,-1,0,1,3,5,6],
  [-6,-4,-2,0,1,3],
  [-4,0,1,2,3,4,5]]
def right2 : Domains 6 := dom [
  [-6,-4,-3,-2,0,5],
  [-3,0,1,3,4,5,6],
  [-6,-5,-4,-2,0,1,2,4,5],
  [-3,-2,0,1,3,5,6],
  [-6,-4,-3,-2,-1,0,3],
  [-4,-2,0,1,3,5]]

def cert : Certificate (finish matrix inverseTranspose) 1 where
  first := profile [0,-6,-5,0,3,2]
  last := profile [5,0,0,6,-1,-4]
  u := left2
  v := right2
  changes := [(left1, right1)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 1, by omega⟩
  p i := entry 0 [2] i.val
  q i := entry 0 [3] i.val
  depth := 0

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block 6 1 :=
  cert.block verified
    [(1,5),(2,4),(0,6)]
    [(0,2),(4,3),(6,1)]
    [(3,1),(2,5),(0,6)]
    [(4,0),(5,3),(6,1)]
    (by decide +kernel)

end Q1Grover.Borrowed.Profile6
