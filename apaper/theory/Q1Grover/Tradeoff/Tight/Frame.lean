import Q1Grover.BorrowedTwoShift
import Q1Grover.BorrowedTwoDifferent

namespace Q1Grover.Borrowed.Tradeoff.Tight
open Width Layer Width.Six Two

/-- Local constraints with one relay and minimum total middle-layer cost. -/
structure Frame {W : Type} (L U V R : Layer W) (x y p q a b : W) : Prop where
  xp : Link U x p
  qa : Link U q a
  qy : Link V q y
  pb : Link V p b
  xy : x ≠ y
  xq : x ≠ q
  yp : y ≠ p
  pq : p ≠ q
  lx : L.Idle x
  vx : V.Idle x
  uy : U.Idle y
  ry : R.Idle y
  lqa : ¬(L.Idle q ∧ L.Idle a)
  rpb : ¬(R.Idle p ∧ R.Idle b)
  va : ¬(V.Idle a ∧ R.Idle a)
  ub : ¬(U.Idle b ∧ L.Idle b)
  left : ∀ i, i = y ∨ i = p → ∃ j, Link L i j ∧ (¬U.Idle j ∨ ¬V.Idle j) ∧ j ≠ y ∧ j ≠ p
  right : ∀ i, i = x ∨ i = q → ∃ j, Link R i j ∧ (¬U.Idle j ∨ ¬V.Idle j) ∧ j ≠ x ∧ j ≠ q
  umove : ∀ i j, Link U i j → i ≠ x → j ≠ x →
    ¬(L.Idle i ∧ L.Idle j) ∧ ¬(V.Idle i ∧ V.Idle j ∧ R.Idle i ∧ R.Idle j)
  vmove : ∀ i j, Link V i j → i ≠ y → j ≠ y →
    ¬(R.Idle i ∧ R.Idle j) ∧ ¬(U.Idle i ∧ U.Idle j ∧ L.Idle i ∧ L.Idle j)

end Q1Grover.Borrowed.Tradeoff.Tight
