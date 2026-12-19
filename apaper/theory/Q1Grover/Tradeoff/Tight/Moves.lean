import Q1Grover.Tradeoff.Tight.Frame

/-! Choose the least middle cost among forms with the same relay layers,
ordinary gate count and action. Both time directions then forbid a shift. -/
namespace Q1Grover.Borrowed.Tradeoff.Tight
open Width Layer Width.Six Two Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {i j : W}

def MiddleMin (D : W → Prop) (L U V R A B : Layer W) : Prop :=
  ∀ X Y Z T, Form D X Y Z T A B →
    full L U V R A B = full X Y Z T A B →
    L.cost + U.cost + V.cost + R.cost = X.cost + Y.cost + Z.cost + T.cost →
    U.cost + V.cost ≤ Y.cost + Z.cost

theorem minimize (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    ∃ X Y Z T, Form D X Y Z T A B ∧ Optimal D X Y Z T A B ∧ MiddleMin D X Y Z T A B ∧
      full X Y Z T A B = full L U V R A B ∧
      X.cost + Y.cost + Z.cost + T.cost = L.cost + U.cost + V.cost + R.cost := by
  let P := fun k => ∃ X Y Z T, Form D X Y Z T A B ∧ full X Y Z T A B = full L U V R A B ∧
    X.cost + Y.cost + Z.cost + T.cost = L.cost + U.cost + V.cost + R.cost ∧ Y.cost + Z.cost = k
  have ex : ∃ k, P k := ⟨_,L,U,V,R,f,rfl,rfl,rfl⟩
  obtain ⟨X,Y,Z,T,h,eq,c,w⟩ := Nat.find_spec ex
  refine ⟨X,Y,Z,T,h,?_,?_,eq,c⟩
  · intro X' Y' Z' T' P' Q' f' a cost
    exact o f' (eq.symm.trans a) (by omega)
  intro X' Y' Z' T' f' a cost
  exact w.trans_le (Nat.find_min' ex ⟨X',Y',Z',T',f',a.symm.trans eq,cost.symm.trans c,rfl⟩)

theorem MiddleMin.rev (m : MiddleMin D L U V R A B) : MiddleMin D R V U L B A := by
  intro X Y Z T f eq c
  have h := m T Z Y X f.rev (by
    funext s
    have e := congrFun eq (full L U V R A B s)
    simpa only [full,run,inv] using congrArg (full T Z Y X A B) e.symm) (by omega)
  omega

private theorem noVR (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (m : MiddleMin D L U V R A B) (ai : A.Idle i) (bi : B.Idle i)
    (aj : A.Idle j) (bj : B.Idle j) (g : V.gate i j) (ri : R.Idle i) (rj : R.Idle j) :
    False := by
  have t := (shiftVR o f ai bi aj bj g ri rj).2
  have h := m _ _ _ _ t (by
    funext s
    unfold full run
    rw [join_act,apartAct (space (ne g) ri rj),peel g]) (by rw [addCost,delCost g]; omega)
  rw [delCost g] at h
  omega

private theorem noUR (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (m : MiddleMin D L U V R A B) (ai : A.Idle i) (bi : B.Idle i)
    (aj : A.Idle j) (bj : B.Idle j) (g : U.gate i j) (vi : V.Idle i) (vj : V.Idle j)
    (ri : R.Idle i) (rj : R.Idle j) : False := by
  have t := (shiftUR o f ai bi aj bj g vi vj ri rj).2
  have h := m _ _ _ _ t (by
    funext s
    unfold full run
    rw [join_act,apartAct (space (ne g) ri rj),apartAct (space (ne g) vi vj),
      apartAct (space (ne g) bi bj),apartAct (space (ne g) ai aj),peel g])
    (by rw [addCost,delCost g]; omega)
  rw [delCost g] at h
  omega

theorem noMove (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (m : MiddleMin D L U V R A B) (ai : A.Idle i) (bi : B.Idle i)
    (aj : A.Idle j) (bj : B.Idle j) (g : Link U i j) :
    ¬(L.Idle i ∧ L.Idle j) ∧ ¬(V.Idle i ∧ V.Idle j ∧ R.Idle i ∧ R.Idle j) := by
  rcases g with g|g
  · exact ⟨fun ⟨li,lj⟩ => noVR o.rev f.rev m.rev bi ai bj aj g li lj,
      fun ⟨vi,vj,ri,rj⟩ => noUR o f m ai bi aj bj g vi vj ri rj⟩
  exact ⟨fun ⟨li,lj⟩ => noVR o.rev f.rev m.rev bj aj bi ai g lj li,
    fun ⟨vi,vj,ri,rj⟩ => noUR o f m aj bj ai bi g vj vi rj ri⟩

end Q1Grover.Borrowed.Tradeoff.Tight
