import Q1Grover.BorrowedProbeBlock

/-! Certificate emitted by `apaper/code/borrowed_depth/emit_profile.py`.
Only the definitions and kernel reductions below are used by Lean. -/
namespace Q1Grover.Borrowed.Profile12
open Probe

def matrix : Fin 12 → Nat := rows [531,1062,2124,393,2137,419,598,1196,385,530,1060,2120]
def inverseTranspose : Fin 12 → Nat := rows [785,1570,3140,2440,528,1056,2112,384,3240,2385,930,1620]

def left1 : Domains 12 := dom [
  [-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,0],
  [-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-1,0],
  [-12,-11,-10,-9,-8,-7,-6,-5,-4,-2,-1,0],
  [-12,-11,-10,-9,-8,-7,-6,-5,-3,-2,-1,0],
  [-10,-2,0,1,3,7],
  [-11,-3,0,2,4,8],
  [-12,-4,0,1,3,5],
  [-9,-1,0,2,4,6],
  [0,1,8],
  [0,2,5],
  [0,3,6],
  [0,4,7]]
def right1 : Domains 12 := dom [
  [-8,-5,0,7,10],
  [-6,-5,0,8,11],
  [-7,-6,0,5,12],
  [-8,-7,0,6,9],
  [0,1,2,3,4,6,7,8,9,10,11,12],
  [0,1,2,3,4,5,7,8,9,10,11,12],
  [0,1,2,3,4,5,6,8,9,10,11,12],
  [0,1,2,3,4,5,6,7,9,10,11,12],
  [-6,-4,0],
  [-7,-1,0],
  [-8,-2,0],
  [-5,-3,0]]

def left2 : Domains 12 := dom [
  [-9,-7,-5,0],
  [-10,-8,-6,0],
  [-11,-7,-5,0],
  [-12,-8,-6,0],
  [-10,0,1],
  [-11,0,2],
  [-12,0,3],
  [-9,0,4],
  [1,8],
  [2,5],
  [3,6],
  [4,7]]
def right2 : Domains 12 := dom [
  [-5,0,10],
  [-6,0,11],
  [-7,0,12],
  [-8,0,9],
  [0,1,2,12],
  [0,2,3,9],
  [0,3,4,10],
  [0,1,4,11],
  [-6,-4],
  [-7,-1],
  [-8,-2],
  [-5,-3]]

def left3 : Domains 12 := dom [
  [-9,-5,0],
  [-10,-6,0],
  [-11,-7,0],
  [-12,-8,0],
  [-10,0,1],
  [-11,0,2],
  [-12,0,3],
  [-9,0,4],
  [1,8],
  [2,5],
  [3,6],
  [4,7]]
def right3 : Domains 12 := dom [
  [-5,0,10],
  [-6,0,11],
  [-7,0,12],
  [-8,0,9],
  [0,1,12],
  [0,2,9],
  [0,3,10],
  [0,4,11],
  [-6,-4],
  [-7,-1],
  [-8,-2],
  [-5,-3]]

def cert : Certificate (finish matrix inverseTranspose) 4 where
  first := profile [0,0,0,0,-10,-11,-12,-9,8,5,6,7]
  last := profile [10,11,12,9,0,0,0,0,-4,-1,-2,-3]
  u := left3
  v := right3
  changes := [(left1, right1), (left2, right2)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 4, by omega⟩
  p i := entry 0 [8,9,10,11] i.val
  q i := entry 0 [11,8,9,10] i.val
  depth := 0

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block 12 4 :=
  cert.block verified
    [(7,8),(4,9),(5,10),(6,11),(0,12),(1,13),(2,14),(3,15)]
    [(0,8),(1,9),(2,10),(3,11),(12,4),(13,5),(14,6),(15,7)]
    [(8,5),(9,6),(10,7),(11,4),(0,12),(1,13),(2,14),(3,15)]
    [(8,3),(9,0),(10,1),(11,2),(12,4),(13,5),(14,6),(15,7)]
    (by decide +kernel)

end Q1Grover.Borrowed.Profile12
