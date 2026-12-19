import Q1Grover.BorrowedExactUpper
import Q1Grover.BorrowedAmbient

/-! State the threshold in terms of availability, as opposed to the
number of touched wires inside one fixed environment. -/
namespace Q1Grover.Borrowed
open Ambient Combine

theorem Ambient.Four.upper {n b : Nat} {F : State (Fin n) → State (Fin n)}
    (h : Four F b) : Four F (worst n) := by
  obtain ⟨_,_,_,_,count,f,g,eq⟩ := of_four h
  have le := kStar_upper f g
  rw [count] at le
  exact (eq _).mpr le

theorem Combine.Attains.threshold {n : Nat} (h : Attains n (worst n)) :
    ∃ F : State (Fin n) → State (Fin n), ∀ b, Four F b ↔ worst n ≤ b := by
  obtain ⟨W,inst,D,L,U,V,R,count,f,g,lower⟩ := h
  subst n
  obtain ⟨F,eq⟩ := four_iff f g
  have tight := Nat.le_antisymm (kStar_upper f g) lower
  exact ⟨F,fun b => by rw [eq,tight]⟩

end Q1Grover.Borrowed
