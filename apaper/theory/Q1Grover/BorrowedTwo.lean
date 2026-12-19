import Q1Grover.BorrowedTwoLow
import Q1Grover.BorrowedTwoDifferent
import Q1Grover.BorrowedTwoClosed

/-! A two-relay minimum is either heterogeneous in its partner sets, or
it has a contact outside the closed six-wire problem. -/
namespace Q1Grover.Borrowed
open Width Layer GateBound Two Ambient

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

theorem Two.overlap_min (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) : Overlap L U V R 13 := by
  by_cases same : partners U A B = partners V B A
  · by_cases l : 0 < (exits L U A B).card
    · exact open_side o f two same l
    by_cases r : 0 < (exits R V B A).card
    · exact (open_side o.rev f.rev (by omega) same.symm r).rev
    exact (closed o f two same (by omega) (by omega)).elim
  exact Nat.le_trans (by decide : 13 ≤ 14) (different o f two same)

theorem Ambient.FourCost.two_lower {n g : Nat} {F : State (Fin n) → State (Fin n)}
    (h : FourCost F 2 g) (no : ¬FourCost F 1 g) : n + 29 ≤ 2*g :=
  lower_of_overlap (c := 13) h no fun m f size => overlap_min m f size

end Q1Grover.Borrowed
