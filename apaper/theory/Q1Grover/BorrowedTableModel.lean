import Q1Grover.BorrowedObservation

namespace Q1Grover.Borrowed.Table

def basis {n : Nat} : Cut.Mask (Fin n) := fun i => 2 ^ i.val

def coordinate {n : Nat} {W : Type} (e : Fin n → W) (k : Nat) (s : State W) :=
  if h : k < n then s (e ⟨k,h⟩) else false

/-- Data action and the two sets of rows used at a cut. A fixed output
coordinate is allowed as long as its input affects another coordinate. -/
structure Model {n : Nat} (F : State (Fin n) → State (Fin n))
    (matrix inverseTranspose : Cut.Mask (Fin n)) : Prop where
  zero : F (fun _ => false) = (fun _ => false)
  nontrivial : ∀ i, (∀ s, F s i = s i) → F (pulse i) = pulse i → False
  matrix_bits : ∀ k : Nat, Cut.bits matrix k = F (Cut.bits basis k)
  inv : ∃ unpack : State (Fin n) → State (Fin n),
    (∀ s, unpack (F s) = s) ∧ unpack (fun _ => false) = (fun _ => false) ∧
    ∀ (k : Nat) (j : Fin n), coordinate id k (unpack (pulse j)) = Cut.bits inverseTranspose k j

end Q1Grover.Borrowed.Table
