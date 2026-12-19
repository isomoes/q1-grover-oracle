import Q1Grover.BorrowedProbeBlock

/-! Certificate emitted by `apaper/code/borrowed_depth/emit_profile.py`.
Only the definitions and kernel reductions below are used by Lean. -/
namespace Q1Grover.Borrowed.Profile8
open Probe

def matrix : Fin 8 → Nat := rows [148,2,55,142,149,246,196,134]
def inverseTranspose : Fin 8 → Nat := rows [181,210,132,8,133,164,228,248]

def left1 : Domains 8 := dom [
  [-8,-7,-6,-5,-4,-3,-2,0,2],
  [-8,-7,-6,-5,-4,-3,-1,0,1],
  [-8,1,6],
  [-8,-7,-6,-5,-3,-2,-1,0,1,2,3,5,6,7,8],
  [-6,1,3,8],
  [-8,-4,-3,-1,0,1,2,3,4,5,7,8],
  [-8,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,8],
  [-7,-5,3]]
def right1 : Domains 8 := dom [
  [-8,-7,-6,-3,5],
  [-8,-7,-6,-5,-4,-3,-1,0,1,3,4,5,6,7,8],
  [-6,-5,-4,0,1,2,4,5,6,7,8],
  [-8,-7,-6,-5,-3,-2,-1,0,1,2,3,5,6,7,8],
  [-6,-3,-1,7,8],
  [-7,-5,-3,0,1,2,4,5,7,8],
  [-6,-5,-4,-3,-1,0,1,2,4,5,8],
  [-7,-5,-4,-3,-1,2]]

def left2 : Domains 8 := dom [
  [-7,-6,-5,-4,-3,-2,0,2],
  [-7,-6,-4,-1,0,1],
  [-8,1,6],
  [-7,-6,0,1,2,6,7],
  [-6,1,8],
  [-4,0,1,2,4,5,7],
  [-6,-4,0,1,2,4,8],
  [3]]
def right2 : Domains 8 := dom [
  [-7,-6,-3,5],
  [-8,-7,-6,-4,-3,0,4],
  [-4,0,1,2,4,5,6,7,8],
  [-7,-6,-3,-2,0,2,3,7,8],
  [-6,-3,-1],
  [-3,0,1,2,4,5,7],
  [-6,-5,-4,-3,0,1,2,4,8],
  [2]]

def left3 : Domains 8 := dom [
  [-7,-6,-5,-4,-2,0],
  [-7,-6,-4,-1,0,1],
  [-8],
  [-6,0,1,2,6,7],
  [-6,1],
  [-4,0,1,2,4,5,7],
  [-6,-4,0,1,2,4],
  [3]]
def right3 : Domains 8 := dom [
  [-7,-6,-3,5],
  [-8],
  [0,1,4,5,6,7],
  [-7,-6,-3,0,3,7],
  [-6,-3,-1],
  [-3,0,1,4,5,7],
  [-6,-4,-3,0,1,4],
  [2]]

def left4 : Domains 8 := dom [
  [-7,-5,-4,-2,0],
  [-7,-6,-4,0,1],
  [-8],
  [-6,0,1,2,6,7],
  [-6,1],
  [-4,0,2,4,5,7],
  [-6,-4,0,1,2],
  [3]]
def right4 : Domains 8 := dom [
  [-7,-6,-3,5],
  [-8],
  [0,1,4,5,6,7],
  [-7,-6,-3,0,7],
  [-6,-3,-1],
  [-3,1,4,5,7],
  [-6,-4,-3,0,1,4],
  [2]]

def cert : Certificate (finish matrix inverseTranspose) 2 where
  first := profile [0,0,-8,7,-6,5,-4,3]
  last := profile [5,-8,0,0,-1,7,-6,2]
  u := left4
  v := right4
  changes := [(left1, right1), (left2, right2), (left3, right3)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 2, by omega⟩
  p i := entry 0 [4,5] i.val
  q i := entry 0 [5,6] i.val
  depth := 1

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block 8 2 :=
  cert.block verified
    [(2,7),(6,3),(4,5),(0,8),(1,9)]
    [(0,4),(1,5),(7,6),(8,2),(9,3)]
    [(5,2),(6,3),(7,4),(0,8),(1,9)]
    [(4,0),(1,7),(6,5),(8,2),(9,3)]
    (by decide +kernel)

end Q1Grover.Borrowed.Profile8
