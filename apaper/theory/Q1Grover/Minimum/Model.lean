import Q1Grover.BorrowedDeadline
import Q1Grover.BorrowedProbeObservation

/-! The data-only coverage and the five-layer obstruction meet at this
interface. A word is a list of lists of ordered (control, target) pairs.
All wire labels are fixed throughout a realization. -/
namespace Q1Grover.Borrowed.Minimum

abbrev Word (n : Nat) := List (BorrowedExample.Layer n)
variable {n : Nat}

def Legal (w : Word n) := ∀ l ∈ w, BorrowedExample.Matching l
def eval (w : Word n) (x : State (Fin n)) := BorrowedExample.run x w

/-- The two flags give reversal in time and reversal of every gate. -/
def twist (w : Word n) (p : Fin n ≃ Fin n) (r d : Bool) : Word n :=
  (if r then w.reverse else w).map fun l =>
    l.map fun (i,j) => if d then (p j,p i) else (p i,p j)

/-- Representatives of the residual cases. No completeness hypothesis on
this list is built into the model. -/
def exceptions : (n : Nat) → List (Word n)
  | 3 => [
    [[(1,2)],[(2,1)],[(1,2)],[(0,2)],[(2,0)],[(0,2)]]]
  | 4 => [
    [[(2,3)],[(3,2)],[(2,3)],[(1,3)],[(3,1)],[(1,3)]],
    [[(2,3)],[(3,2)],[(1,3)],[(3,1)],[(1,3)],[(0,3),(2,1)]],
    [[(2,3)],[(3,2)],[(1,3)],[(3,1)],[(0,2),(1,3)],[(0,3),(2,1)]],
    [[(1,3)],[(3,1)],[(1,3)],[(0,3),(1,2)],[(3,0),(2,1)],[(0,3),(1,2)]],
    [[(2,3)],[(1,3)],[(3,1)],[(1,3)],[(0,3),(1,2)],[(3,0),(2,1)]],
    [[(2,3)],[(1,2)],[(0,2),(3,1)],[(0,1),(2,3)],[(3,0),(1,2)],[(2,0),(3,1)]],
    [[(2,3)],[(2,1)],[(1,2)],[(0,2)],[(2,0),(1,3)],[(0,1),(3,2)]],
    [[(2,3)],[(1,2)],[(0,2),(3,1)],[(2,0),(1,3)],[(0,3)],[(3,0)]]]
  | _ => []

def Covered (F : State (Fin n) → State (Fin n)) : Prop :=
  (∃ w : Word n, Legal w ∧ w.length ≤ 5 ∧ eval w = F) ∨
  (∃ w ∈ exceptions n, ∃ (p : Fin n ≃ Fin n) (r d : Bool), eval (twist w p r d) = F)

end Q1Grover.Borrowed.Minimum
