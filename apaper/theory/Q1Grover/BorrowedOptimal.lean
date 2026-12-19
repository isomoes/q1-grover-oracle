import Q1Grover.BorrowedOne
import Q1Grover.BorrowedSixPartners

/-! Minimal relay count with the expanded gate cost as cap.
All data matchings, including the first and last, may change. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

def Optimal (D : W → Prop) (L U V R A B : Layer W) :=
  ∀ {X Y Z T P Q : Layer W}, Form D X Y Z T P Q →
    full L U V R A B = full X Y Z T P Q →
    X.cost + Y.cost + Z.cost + T.cost + 4*(P.cost+Q.cost) ≤
      L.cost + U.cost + V.cost + R.cost + 4*(A.cost+B.cost) →
    A.cost + B.cost ≤ P.cost + Q.cost

theorem Optimal.tight (h : Optimal D L U V R A B) : Tight D L U V R A B := by
  intro X Y Z T P Q f eq c
  by_contra bad
  exact bad (h f eq (by omega))

theorem Optimal.rev (h : Optimal D L U V R A B) : Optimal D R V U L B A := by
  intro X Y Z T P Q f eq c
  have t := h f.rev (by
    funext s
    have e := congrFun eq (full L U V R A B s)
    simpa only [full,run,inv] using congrArg (full T Z Y X Q P) e.symm) (by omega)
  omega

end Q1Grover.Borrowed.Two
