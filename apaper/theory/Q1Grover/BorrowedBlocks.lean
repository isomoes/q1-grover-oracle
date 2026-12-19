import Q1Grover.BorrowedCopies
import Q1Grover.BorrowedCutProof
import Q1Grover.BorrowedObservation

/-! The width threshold for arbitrarily many parallel copies of the
five-wire witness. No restriction on intermediate cross-block gates. -/

namespace Q1Grover.Borrowed.Copies

open BorrowedExample (dataWires target)
open Cut (Index)

variable {k b : Nat} {L U V R : Layer (Wires k b)}

theorem forced (h : ∀ s, run L U V R s = goal s) (i : Fin k) :
    L.gate (block i 1) (block i 2) ∧ L.gate (block i 3) (block i 4) ∧
    ∃ a, ¬dataWires (block i) a ∧ L.gate (block i 0) a := by
  have out (s) : run L U V R s ∘ block i = target (s ∘ block i) := by rw [h]; rfl
  apply Cut.first_forced
  refine Cut.observable (block_inj i) out ?_
  intro s hs
  rw [h]
  exact supported i s hs

/-- Every local target of the forced send must be outside *all* copies.
In another block the sole remaining endpoint must also be a control. -/
theorem sends (h : ∀ s, run L U V R s = goal s) (i : Fin k) :
    ∃ a : Fin b, L.gate (block i 0) (.inr a) := by
  obtain ⟨_,_,w,_,send⟩ := forced h i
  rcases w with ⟨t,j⟩|a
  · obtain ⟨one,three,w,_,zero⟩ := forced h t
    have distinct (m : Index) (ne : m ≠ 0) : block (b := b) i 0 ≠ block t m := by
      intro eq
      exact ne (congrArg Prod.snd (Sum.inl.inj eq)).symm
    fin_cases j
    · exact (L.separate send zero).elim
    · exact (L.separate send one).elim
    · exact (distinct 1 (by decide) (L.in_eq send one)).elim
    · exact (L.separate send three).elim
    · exact (distinct 3 (by decide) (L.in_eq send three)).elim
  exact ⟨a,send⟩

theorem lower (h : ∀ s, run L U V R s = goal s) : k ≤ b := by
  let a := fun i => Classical.choose (sends h i)
  have hit (i) : L.gate (block i 0) (.inr (a i)) := Classical.choose_spec (sends h i)
  have inj : Function.Injective a := by
    intro i t eq
    have g := hit i
    rw [eq] at g
    exact congrArg Prod.fst (Sum.inl.inj (L.in_eq g (hit t)))
  simpa using Fintype.card_le_of_injective a inj

/-- A shorter implementation could start with an empty matching. -/
theorem no_three (pos : 0 < k) (U V R : Layer (Wires k b)) :
    ¬∀ s, run .empty U V R s = goal s :=
  fun h => (forced h ⟨0,pos⟩).1

theorem four_iff (k b : Nat) :
    (∃ L U V R : Layer (Wires k b), ∀ s, run L U V R s = goal s) ↔ k ≤ b :=
  ⟨fun ⟨_,_,_,_,h⟩ => lower h, four⟩

/-- Depth is exactly 5 below k borrowed wires, and exactly 4 at or above k. -/
theorem threshold (pos : 0 < k) (b : Nat) :
    (∃ L U E V R : Layer (Wires k b), ∀ s, R.act (V.act (E.act (U.act (L.act s)))) = goal s) ∧
    ((∃ L U V R : Layer (Wires k b), ∀ s, run L U V R s = goal s) ↔ k ≤ b) ∧
    ∀ U V R : Layer (Wires k b), ¬∀ s, run .empty U V R s = goal s :=
  ⟨five, four_iff k b, no_three pos⟩

end Q1Grover.Borrowed.Copies
