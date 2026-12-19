import Q1Grover.BorrowedTableCost

/-! Two-relay cost certificate emitted by `apaper/code/borrowed_depth/emit_pair.py`.
Neither the search nor the emitter is part of the proof checker. -/
namespace Q1Grover.Borrowed.Pair8
open Probe

def matrix : Fin 8 → Nat := rows [69,206,55,27,35,50,68,204]
def inverseTranspose : Fin 8 → Nat := rows [117,170,68,136,184,220,181,42]

def left1 : Domains 8 := dom [
  [-8,-7,-6,-5,-4,-3,-2,0,3,7],
  [-8,-7,-6,-5,-4,-3,-1,0],
  [-8,-7,0,1,5],
  [-8,-7,0,1,2,3,5,6],
  [-8,-6,-4,-2,-1,1,3,7],
  [-1,0,1,2,4,5],
  [-8,-4,0,1,3,5],
  [0,1,2,3,4,5,6,7]]
def right1 : Domains 8 := dom [
  [-6,-5,-4,-3,-2,0,7,8],
  [-5,-4,0,7,8],
  [0,1,2,4,5,6,7,8],
  [-8,-2,0,1,2,3,5,6,7,8],
  [-8,-4,-2,1,3,4,6,7],
  [-5,-4,-3,-1,0,4],
  [-8,-6,-5,-4,-3,-2,-1,0],
  [-5,-4,-2,0,1,7]]

def left2 : Domains 8 := dom [
  [-8,-7,-6,-5,-4,-3,0],
  [-8,-6,-4,0],
  [-8,-7,0,1],
  [-8,0,1,2,5],
  [-6,1],
  [2,5],
  [-8,0,1,3],
  [0,1,2,3,4,5,7]]
def right2 : Domains 8 := dom [
  [-5,-4,-3,0,7],
  [-4,0,7,8],
  [0,1,6,7],
  [0,1,2,5,6,7,8],
  [-4,6],
  [-5,-3],
  [-8,-5,-4,-3,-2,-1,0],
  [-4,-2,0,7]]

def left3 : Domains 8 := dom [
  [-8,-7,-5,-4,-3,0],
  [-8,-6,-4,0],
  [-8,-7,0,1],
  [-8,0,2],
  [-6,1],
  [5],
  [-8,0,1,3],
  [0,1,2,3,4,7]]
def right3 : Domains 8 := dom [
  [-3,0,7],
  [-4,0,7,8],
  [0,1,6,7],
  [0,1,2,5,7,8],
  [-4,6],
  [-5],
  [-8,-4,-3,-2,-1,0],
  [-4,-2,0,7]]

def left4 : Domains 8 := dom [
  [-8,-7,-3,0],
  [-8,-4,0],
  [-7,1],
  [-8,2],
  [-6],
  [5],
  [-8,0,1,3],
  [0,1,2,3,4,7]]
def right4 : Domains 8 := dom [
  [-3,7],
  [-4,8],
  [0,1,7],
  [0,2,7,8],
  [6],
  [-5],
  [-8,-4,-3,-2,-1,0],
  [-4,-2,0,7]]

def left5 : Domains 8 := dom [
  [-8,-3,0],
  [-4,0],
  [-7,1],
  [-8,2],
  [-6],
  [5],
  [-8,3],
  [0,1,4,7]]
def right5 : Domains 8 := dom [
  [-3,7],
  [-4,8],
  [0,1],
  [0,2,7],
  [6],
  [-5],
  [-8,-4,-1,0],
  [-2,7]]

def left6 : Domains 8 := dom [
  [-8,-3,0],
  [-4,0],
  [-7],
  [-8,2],
  [-6],
  [5],
  [-8,3],
  [0,1,4,7]]
def right6 : Domains 8 := dom [
  [-3,7],
  [8],
  [0,1],
  [0,2,7],
  [6],
  [-5],
  [-8,-4,-1,0],
  [-2,7]]

def left7 : Domains 8 := dom [
  [-8,0],
  [-4,0],
  [-7],
  [-8,2],
  [-6],
  [5],
  [3],
  [0,1,4]]
def right7 : Domains 8 := dom [
  [-3,7],
  [8],
  [0,1],
  [0,7],
  [6],
  [-5],
  [-4,-1,0],
  [-2]]

def cert : Certificate (finish matrix inverseTranspose) 2 where
  first := profile [0,0,-7,-8,-6,5,3,4]
  last := profile [7,8,0,0,6,-5,-1,-2]
  u := left7
  v := right7
  changes := [(left1, right1), (left2, right2), (left3, right3), (left4, right4), (left5, right5), (left6, right6)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 2, by omega⟩
  p i := entry 0 [4,5] i.val
  q i := entry 0 [5,4] i.val
  depth := 0

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.CostBlock 8 2 19 :=
  cert.costBlock verified
    [(2,6),(3,7),(4,5),(0,8),(1,9)]
    [(0,4),(1,5),(8,2),(9,3)]
    [(4,3),(5,2),(6,7),(0,8),(1,9)]
    [(5,4),(6,0),(7,1),(8,2),(9,3)]
    (by decide +kernel)

end Q1Grover.Borrowed.Pair8
