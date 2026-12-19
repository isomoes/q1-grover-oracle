import Q1Grover.BorrowedNineOuter
import Q1Grover.BorrowedProbePaths

namespace Q1Grover.Borrowed.Nine
open Probe Probe.Port Filter

set_option maxHeartbeats 2000000 in
theorem inner_checked : ∀ i : J,
    checkPath 0 board first last (x i) (y i) (p i) (p (i+2)) = true := by
  decide +kernel

variable {W : Type} {e : I → W} {L U V R : Layer W}

theorem required (inj : Function.Injective e) (obs : Observation board e L U V R) :
    Required e L U V R := by
  obtain ⟨l,r,z,localObs⟩ := obs
  obtain ⟨rfl,rfl⟩ := Filter.outer localObs
  have fix (i : J) := fixed_of inj localObs (inner_checked i)
  refine ⟨fun i => ?_,fun i => (fix i).front,fun i => ?_,fun i => ?_,
    fun i => (fix i).forward,fun i => (fix i).reverse⟩
  · exact (localObs.left.src _ _).mp ((by decide : ∀ j : J, first (prevY j) = src (p j)) i)
  · have eq : ∀ j : J, p (j + 1 + 2) = p j := by decide
    have g := (fix (i+1)).back
    rw [eq] at g
    exact g
  exact (localObs.right.src _ _).mp ((by decide : ∀ j : J, last (p j) = src (x j)) i)

end Q1Grover.Borrowed.Nine
