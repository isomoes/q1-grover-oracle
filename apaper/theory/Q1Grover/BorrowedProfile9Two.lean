import Q1Grover.BorrowedProbeBlock

/-! Nine data wires and exactly two relays, from `spread-65` in
`2026-12-18-borrowed-spectrum`. All reductions are checked by the kernel. -/

namespace Q1Grover.Borrowed.Profile9Two
open Probe

def matrix : Fin 9 → Nat := rows [303,82,213,27,193,38,80,208,302]
def inverseTranspose : Fin 9 → Nat := rows [117,298,36,264,344,288,490,508,373]

def left1 : Domains 9 := dom [
  [-9,-8,-7,-6,-5,-4,-3,-2,0], [-9,-8,-7,-6,-5,-4,-3,-1,0,8],
  [-9,-6,-4,-2,0,1,5,7,8], [-9,-6,-3,0,1,2,5,7,8], [-9,-7,-4,1,3],
  [-9,-4,0,2,3,5,7], [-8,1,3,5], [-9,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,9],
  [-6,0,1,2,3,4,5,6,7,8]]
def right1 : Domains 9 := dom [
  [-8,-3,6,9], [-6,-5,-4,-3,0,7,8], [-6,0,1,2,4,5,6,7,8,9],
  [-9,-6,-1,0,1,2,3,5,6,7,8,9], [-4,1,3,7,8,9],
  [-9,-8,-7,-5,-4,-3,-2,-1,0,1,2,3,4,5,7,8,9],
  [-9,-8,-6,-5,-4,-3,-2,-1,0,8], [-9,-5,-4,-3,-1,0,2,7], [-1,6]]

def left2 : Domains 9 := dom [
  [-9,-8,-7,-5,-4,-3,0], [-9,-8,-6,-4,0,8], [-9,-6,0,1,8], [-9,0,1,2,8],
  [-7,1], [-9,2,3], [-8,1,5], [-9,-4,-3,-2,0,2,7], [0,1,2,3,4,5,6,8]]
def right2 : Domains 9 := dom [
  [9], [-6,-4,-3,0,7], [-6,0,1,2,6,7,8], [-6,0,2,5,6,7,8], [-4,7,8],
  [-4,0,2,3,4,7], [-8,-6,-5,-4,-3,-2,0], [-5,-3,7], [-1,6]]

def left3 : Domains 9 := dom [
  [-9,-5,-4,-3,0], [-9,-8,-6,-4,0,8], [-9,-6,0,1,8], [-9,0,1,2,8],
  [-7,1], [-9,2,3], [-8,5], [-9,-4,-3,-2,0,2], [0,1,2,3,4,6,8]]
def right3 : Domains 9 := dom [
  [9], [-6,-4,-3,0,7], [-6,0,2,7,8], [-6,0,2,5,6,7], [-4,8],
  [-4,0,2,3,4,7], [-8,-6,-5,-4,-3,-2,0], [-5,-3,7], [-1]]

def left4 : Domains 9 := dom [
  [-9,-5,-4,-3,0], [-9,-8,-6,-4,0,8], [-9,-6,0,1,8], [-9,1,2,8],
  [-7,1], [-9,2,3], [5], [-9,-4,-3,-2,0,2], [0,1,2,3,4,6,8]]
def right4 : Domains 9 := dom [
  [9], [-6,-4,-3,0,7], [-6,0,2,7,8], [-6,0,2,5,6,7], [-4,8],
  [-4,0,2,3,4,7], [-8,-6,-4,-3,-2,0], [-5,7], [-1]]

def left5 : Domains 9 := dom [
  [-9,-4,-3,0], [-9,-8,-6,-4,0,8], [-9,-6,1,8], [-9,2,8],
  [-7], [-9,2,3], [5], [-9,-4,-3,-2,0,2], [0,1,2,3,4,6,8]]
def right5 : Domains 9 := dom [
  [9], [-6,-4,-3,0,7], [-6,0,2,7], [-6,0,2,5,6,7], [-4,8],
  [-4,0,2,3,4,7], [-8,-6,-4,-3,-2,0], [-5,7], [-1]]

def left6 : Domains 9 := dom [
  [-9,-3,0], [-9,-8,-6,-4,0,8], [-9,-6,1,8], [-9,2,8],
  [-7], [-9,2,3], [5], [-9,-4,-3,-2,0,2], [0,1,2,3,4,6,8]]

def cert : Certificate (finish matrix inverseTranspose) 2 where
  first := profile [0,0,-6,-9,-7,3,5,0,4]
  last := profile [9,7,0,0,8,0,-2,-5,-1]
  u := left6
  v := right5
  changes := [(left1,right1), (left2,right2), (left3,right3), (left4,right4), (left5,right5)]
  x i := ⟨i.val, by omega⟩
  y i := ⟨i.val + 2, by omega⟩
  p i := entry 0 [4,5] i.val
  q i := entry 0 [7,4] i.val
  depth := 0

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

theorem filter_ok : cert.filters = true := by decide +kernel
theorem outer_ok : cert.outerCheck = true := by decide +kernel
theorem paths_ok : cert.paths = true := by decide +kernel

theorem verified : cert.Verified :=
  ⟨filter_ok,outer_ok,paths_ok,by decide +kernel⟩

theorem block : Combine.Block 9 2 :=
  cert.block verified
    [(2,5),(3,8),(4,6),(0,9),(1,10)]
    [(0,4),(1,5),(6,7),(9,2),(10,3)]
    [(7,2),(4,3),(5,8),(0,9),(1,10)]
    [(8,0),(6,1),(7,4),(9,2),(10,3)]
    (by decide +kernel)

end Q1Grover.Borrowed.Profile9Two
