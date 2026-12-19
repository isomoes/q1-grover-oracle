import Q1Grover.BorrowedDual

/-! A five-wire observation of a larger circuit. A row is a pair of masks:
which block inputs reach the wire in the primal and inverse transpose.
Only these ten bits per wire enter the local obstruction. -/

namespace Q1Grover.Borrowed.Cut

open BorrowedExample (five initial matrix dataWires step layers)

abbrev Index := Fin 5
abbrev Row := Nat × Nat
abbrev Board := Index → Row
abbrev Gates := BorrowedExample.Layer 5

def start : Board := fun j => (initial j, initial j)
def finish : Board := fun j => (matrix j, five 31 6 26 7 8 j)

def evolve (x : Board) (l : Gates) : Board := fun j =>
  (step (fun i => (x i).1) l j, step (fun i => (x i).2) (l.map Prod.swap) j)

def primal (x : Board) (i j : Index) : Row := ((x j).1 ^^^ (x i).1, (x j).2)
def dual (x : Board) (i j : Index) : Row := ((x j).1, (x j).2 ^^^ (x i).2)

/-- Overapproximation: the middle wire can keep its row, or change one
mask. A contribution from the wire itself can only have gone outside,
so its two masks were unchanged by the outer matching. -/
def Reach (a x : Board) (j : Index) (p : Row) : Prop :=
  p = x j ∨ ∃ i, (i ≠ j ∨ x i = a i) ∧ (p = primal x i j ∨ p = dual x i j)

/-- If the first matching sends no block bit outside, two steps give
exactly the internal primal mask. Only the dual can pick up a return. -/
def Weak (a x : Board) (u : Gates) (j : Index) (p : Row) : Prop :=
  p = evolve x u j ∨ ∃ i, x i = a i ∧
    p = ((evolve x u j).1, (evolve x u j).2 ^^^ (a i).2)

variable {W : Type}

def Inside (e : Index → W) (L : Layer W) (l : Gates) : Prop :=
  ∀ i j, L.gate (e i) (e j) ↔ (i,j) ∈ l

def NoSend (e : Index → W) (L : Layer W) : Prop :=
  ∀ i a, L.gate (e i) a → dataWires e a

/-- Only necessary conditions are imposed on the two outer matchings
and midpoint. The forward and backward midpoint must be the same. -/
def Observable (e : Index → W) (L R : Layer W) : Prop :=
  ∃ l ∈ layers, ∃ r ∈ layers, Inside e L l ∧ Inside e R r ∧
    ∃ z : Board, (∀ j, Reach start (evolve start l) j (z j)) ∧
      (∀ j, Reach finish (evolve finish r) j (z j)) ∧
      (NoSend e L → ∃ u ∈ layers, ∀ j, Weak start (evolve start l) u j (z j))

end Q1Grover.Borrowed.Cut
