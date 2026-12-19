import Q1Grover.BorrowedNine
import Q1Grover.BorrowedProbeBlock

/-! The handwritten nine-wire certificate reuses the two outer checks
and the three interior path checks of the parallel-copy proof. -/
namespace Q1Grover.Borrowed.Profile9
open Probe Nine

def cert : Certificate board 3 where
  first := Filter.first
  last := Filter.last
  u := Filter.left₂
  v := Filter.right₂
  changes := [(Filter.left₁,Filter.right₁)]
  x := x
  y := y
  p := p
  q i := p (i+2)
  depth := 0

theorem verified : cert.Verified := by
  constructor
  · change (check board initial initial Filter.left₁ Filter.right₁ &&
      check board Filter.left₁ Filter.right₁ Filter.left₂ Filter.right₂) = true
    rw [Filter.checked₁,Filter.checked₂]; rfl
  · exact Filter.checked
  · exact List.all_eq_true.mpr fun i _ => inner_checked i
  · exact fun _ _ eq => Fin.ext (congrArg (@Fin.val 9) eq)

set_option maxHeartbeats 2000000 in
theorem block : Combine.Block 9 3 :=
  cert.block verified
    (Nine.Copies.first 12 ++ Nine.Copies.put)
    (Nine.Copies.second 12 ++ Nine.Copies.send)
    (Nine.Copies.third 12 ++ Nine.Copies.put)
    (Nine.Copies.fourth 12 ++ Nine.Copies.send)
    (by decide +kernel)

end Q1Grover.Borrowed.Profile9
