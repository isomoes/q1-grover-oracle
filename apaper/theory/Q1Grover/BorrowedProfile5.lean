import Q1Grover.BorrowedProbeBlock

/-! Certificate emitted by `apaper/code/borrowed_depth/emit_profile.py`.
Only the definitions and kernel reductions below are used by Lean. -/
namespace Q1Grover.Borrowed.Profile5
open Probe

def matrix : Fin 5 → Nat := rows [22,5,6,23,24]
def inverseTranspose : Fin 5 → Nat := rows [31,6,26,7,8]

def left1 : Domains 5 := dom [
  [-5,-4,-3,-2,0,3],
  [-3,-1,0,1,4,5],
  [-5,-1,0,1,2,5],
  [-5,-1,1,2,3],
  [-3,-2,-1,0,1,2,3,4]]
def right1 : Domains 5 := dom [
  [-5,-3,-2,2,3,4],
  [-5,-4,0,1,3,4,5],
  [-5,-4,-2,-1,0,1],
  [-2,-1,1,5],
  [-4,-3,-2,-1,0,1,2,3,4]]

def left2 : Domains 5 := dom [
  [-5,-4,-3,-2,0,3],
  [-3,0,1,5],
  [-5,-1,0,1,2,5],
  [-5,1],
  [-3,-2,0,1,3,4]]
def right2 : Domains 5 := dom [
  [-5,-3,-2,3,4],
  [0,1,3,4,5],
  [-5,-2,-1,0,1],
  [-2,-1,5],
  [-4,-2,0,1,2,3]]

def left3 : Domains 5 := dom [
  [-4,-3,-2,0,3],
  [-3,0,1,5],
  [-5,-1,0,1,2,5],
  [-5,1],
  [4]]
def right3 : Domains 5 := dom [
  [-5,-3,-2,4],
  [0,1,3,4,5],
  [-5,-2,-1,0,1],
  [-2,-1,5],
  [-4,-2,0,1,3]]

def left4 : Domains 5 := dom [
  [-3,-2,0,3],
  [-3,0,1],
  [-1,0,1,2],
  [-5],
  [4]]
def right4 : Domains 5 := dom [
  [-5,-3,-2,4],
  [0,1,3,4,5],
  [-5,-2,0],
  [-1],
  [-4,-2,0,1,3]]

def left5 : Domains 5 := dom [
  [-3,-2,0],
  [-3,0,1],
  [-1,0,1,2],
  [-5],
  [4]]
def right5 : Domains 5 := dom [
  [4],
  [0,3,5],
  [-5,-2,0],
  [-1],
  [-2,0,3]]

def left6 : Domains 5 := dom [
  [-3,-2,0],
  [-3,0,1],
  [0,1,2],
  [-5],
  [4]]
def right6 : Domains 5 := dom [
  [4],
  [0,3,5],
  [-5,-2,0],
  [-1],
  [-2,0,3]]

def cert : Certificate (finish matrix inverseTranspose) 1 where
  first := profile [0,-3,2,-5,4]
  last := profile [4,0,-5,-1,3]
  u := left6
  v := right6
  changes := [(left1, right1), (left2, right2), (left3, right3), (left4, right4), (left5, right5)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 1, by omega⟩
  p i := entry 0 [3] i.val
  q i := entry 0 [2] i.val
  depth := 0

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block 5 1 :=
  cert.block verified
    [(1,2),(3,4),(0,5)]
    [(0,3),(2,4),(5,1)]
    [(2,1),(4,3),(0,5)]
    [(3,0),(2,4),(5,1)]
    (by decide +kernel)

end Q1Grover.Borrowed.Profile5
