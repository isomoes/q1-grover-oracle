import Q1Grover.BorrowedWidth
import Q1Grover.BorrowedSmall
import Q1Grover.BorrowedBridge

/-! The minimum data width of a four-layer separation, and the gate cost
of the minimum borrowed width for the same action in a fixed environment. -/

namespace Q1Grover.Borrowed
open Layer Classical
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R : Layer W}

def DataFour (D : W → Prop) (F : State W → State W) : Prop :=
  ∃ P Q S T : Layer W, Only D P ∧ Only D Q ∧ Only D S ∧ Only D T ∧ run P Q S T = F

theorem four_small (f : Restores D (run L U V R)) (g : Independent D (run L U V R))
    (n : Width.dataCount D ≤ 4) : DataFour D (run L U V R) := by
  obtain ⟨_,_,e,eq,_⟩ := Expansion.reexpand_cost f g
  obtain ⟨X,Y,A,B,h,mid,_,_,_,bound⟩ := Width.compress (Width.ofExpansion e)
  have fa : RowFits A (L.restrict D) X Y (R.restrict D) :=
    fun _ _ a => ⟨⟨(h.outerA a).1,(h.back.right a).1,(h.front.left a).1⟩,
      (h.front.left a).2,(h.outerA a).2,(h.back.right a).2⟩
  have fb : RowFits B (R.restrict D) Y X (L.restrict D) :=
    fun _ _ b => ⟨⟨(h.outerB b).1,(h.front.right b).1,(h.back.left b).1⟩,
      (h.back.left b).2,(h.outerB b).2,(h.front.right b).2⟩
  obtain ⟨P,Q,S,T,p,q,s,t,act⟩ :=
    Small.four_data n h.l h.u h.v h.r h.a h.b fa fb (by omega)
  refine ⟨P,Q,S,T,p,q,s,t,?_⟩
  funext x
  rw [act,← eq,e.correct]
  exact congrArg (R.restrict D).act (congrFun mid.symm ((L.restrict D).act x))

theorem separation_lower (f : Restores D (run L U V R)) (g : Independent D (run L U V R))
    (sep : ¬ DataFour D (run L U V R)) : 5 ≤ Width.dataCount D := by
  by_contra h
  exact sep (four_small f g (by omega))

/-- A four-layer representative supplies feasibility. The predicate minimized
by `kStar` depends only on its full state action and the chosen data wires. -/
theorem width_feasible (D : W → Prop) (L U V R : Layer W) :
    ∃ n, ∃ P Q S T : Layer W, run P Q S T = run L U V R ∧
      (usedBorrowed D P Q S T).card = n :=
  ⟨_,L,U,V,R,rfl,rfl⟩

def kStar (D : W → Prop) (L U V R : Layer W) :=
  Nat.find (width_feasible D L U V R)

theorem kStar_attained (D : W → Prop) (L U V R : Layer W) :
    ∃ P Q S T : Layer W, run P Q S T = run L U V R ∧
      (usedBorrowed D P Q S T).card = kStar D L U V R :=
  Nat.find_spec (width_feasible D L U V R)

theorem kStar_le (D : W → Prop) {P Q S T : Layer W}
    (eq : run P Q S T = run L U V R) :
    kStar D L U V R ≤ (usedBorrowed D P Q S T).card :=
  Nat.find_min' (width_feasible D L U V R) ⟨P,Q,S,T,eq,rfl⟩

theorem kStar_pos (sep : ¬ DataFour D (run L U V R)) : 0 < kStar D L U V R := by
  obtain ⟨P,Q,S,T,eq,w⟩ := kStar_attained D L U V R
  rw [← w]
  by_contra h
  have idle (i : W) (hi : ¬D i) : P.Idle i ∧ Q.Idle i ∧ S.Idle i ∧ T.Idle i := by
    by_contra active
    exact h (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,active⟩⟩)
  have only (M : Layer W) (a : ∀ i, ¬D i → M.Idle i) : Only D M := by
    intro i j e
    exact ⟨byContradiction fun hi => (a i hi).1 ⟨_,e⟩,
      byContradiction fun hj => (a j hj).2 ⟨_,e⟩⟩
  exact sep ⟨P,Q,S,T,only P (fun i n => (idle i n).1),only Q (fun i n => (idle i n).2.1),
    only S (fun i n => (idle i n).2.2.1),only T (fun i n => (idle i n).2.2.2),eq⟩

/-- Pointwise cost comparison, hence applicable also to a gate-minimal
four-layer implementation. No minimization over the five-layer side is needed. -/
theorem five_cost_kStar (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧
      (L.restrict D).cost + X.cost + Y.cost + Z.cost + (R.restrict D).cost +
        3 * kStar D L U V R ≤ L.cost + U.cost + V.cost + R.cost ∧
      ∀ s, run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  obtain ⟨_,⟨_,_,_,_,eq,w,_⟩,X,Y,Z,x,y,z,c,act⟩ := four_and_five_cost f g
  have bound := (kStar_le D eq).trans_eq w
  exact ⟨X,Y,Z,x,y,z,by omega,act⟩

end
end Q1Grover.Borrowed

namespace Q1Grover.BorrowedExample
open Borrowed Classical

/-- The same six-wire action witnesses the sharp bound in `separation_lower`.
Even the competing data-only matchings may be specified on all six wires. -/
theorem threshold_witness :
    ∃ (D : Fin 6 → Prop) (L U V R : Borrowed.Layer (Fin 6)),
      Width.dataCount D = 5 ∧ Restores D (Borrowed.run L U V R) ∧
      Independent D (Borrowed.run L U V R) ∧ ¬ DataFour D (Borrowed.run L U V R) ∧
      ∀ x y, Borrowed.run L U V R (extend x y) = extend (target x) y := by
  obtain ⟨L,U,V,R,act⟩ := four_on_six
  let e : Fin 5 → Fin 6 := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val 6) h)
  let D := dataWires e
  have size : Width.dataCount D = 5 := by
    have eq : Finset.univ.filter D = Finset.univ.image e := by
      ext i
      simp [D,dataWires]
    rw [Width.dataCount,eq,Finset.card_image_of_injOn (fun _ _ _ _ h => inj h)]
    simp
  have readBack (x : Bits 5) (y : Bool) : extend x y ∘ e = x := by
    funext i
    simp [e,extend]
  have decomp (s : Bits 6) : extend (s ∘ e) (s 5) = s := by
    funext i
    unfold extend
    split
    · rfl
    · have h : i = 5 := by omega
      rw [h]
  have out (s : Bits 6) :
      Borrowed.run L U V R s = extend (target (s ∘ e)) (s 5) :=
    (congrArg (Borrowed.run L U V R) (decomp s).symm).trans (act _ _)
  refine ⟨D,L,U,V,R,size,?_,?_,?_,act⟩
  · intro s i hi
    have h : ¬i.val < 5 := fun lt => hi ⟨⟨i.val,lt⟩,rfl⟩
    have last : i = 5 := by omega
    rw [out,extend,dif_neg h,last]
  · rintro s t st _ ⟨i,rfl⟩
    have same : s ∘ e = t ∘ e := funext fun j => st _ ⟨j,rfl⟩
    rw [out,out,same]
    exact (congrFun (readBack _ (s 5)) i).trans (congrFun (readBack _ (t 5)) i).symm
  · rintro ⟨P,Q,S,T,p,q,s,t,eq⟩
    have step (M : Borrowed.Layer (Fin 6)) (m : Borrowed.Layer.Only D M) (z : Bits 6) :
        M.act z ∘ e = (induced inj M).act (z ∘ e) := by
      have same : M.restrict D = M := by
        have gates : (M.restrict D).gate = M.gate := by
          funext i j
          exact propext ⟨fun g => g.1,fun g => ⟨g,m g⟩⟩
        generalize M.restrict D = N at gates ⊢
        cases M; cases N; simp_all
      exact (congrArg (fun X : Borrowed.Layer (Fin 6) => X.act z ∘ e) same.symm).trans
        (induced_act inj M z)
    apply no_four_rel (induced inj P) (induced inj Q) (induced inj S) (induced inj T)
    intro x
    have check := congrArg (fun z : Bits 6 => z ∘ e) ((congrFun eq (extend x false)).trans
      (act x false))
    simpa only [Borrowed.run,step T t,step S s,step Q q,step P p,readBack] using check

end Q1Grover.BorrowedExample
