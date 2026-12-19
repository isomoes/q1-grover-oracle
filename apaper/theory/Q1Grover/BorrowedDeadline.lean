import Q1Grover.BorrowedExactBase

/-! Three and five layers on labeled data and workspace. In the
four-to-five direction retain the gate budget as well as the action. -/
namespace Q1Grover.Borrowed.Ambient
open Layer
open BorrowedExample (induced induced_act)

variable {n b k g : Nat} {F : State (Fin n) → State (Fin n)}

def Three (F : State (Fin n) → State (Fin n)) (b : Nat) : Prop :=
  ∃ L U V : Layer (Fin n ⊕ Fin b), ∀ s,
    run L U V .empty s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

def Five (F : State (Fin n) → State (Fin n)) (b : Nat) : Prop :=
  ∃ L U E V R : Layer (Fin n ⊕ Fin b), ∀ s,
    R.act (V.act (E.act (U.act (L.act s)))) = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

def DataFiveCost (F : State (Fin n) → State (Fin n)) (g : Nat) : Prop :=
  ∃ L U E V R : Layer (Fin n),
    (∀ s, R.act (V.act (E.act (U.act (L.act s)))) = F s) ∧
    L.cost + U.cost + E.cost + V.cost + R.cost ≤ g

theorem Three.four_zero (h : Three F b) : Four F 0 := by
  obtain ⟨L,U,V,act⟩ := h
  obtain ⟨f,i,_,iff⟩ := contract act
  have eq : DataFour data (run L U V .empty) :=
    ⟨_,_,_,.empty,restrict_only _ L,restrict_only _ U,restrict_only _ V,
      fun _ _ h => h.elim,(funext (three_delete f i)).symm⟩
  exact (iff 0).mpr eq.width_zero.le

theorem Four.data_of_zero (h : Four F 0) :
    ∃ L U V R : Layer (Fin n), ∀ x, run L U V R x = F x := by
  obtain ⟨L,U,V,R,eq⟩ := h
  let e : Fin n ≃ Fin n ⊕ Fin 0 :=
    ⟨.inl,Sum.elim id Fin.elim0,fun _ => rfl,by rintro (i|i); rfl; exact Fin.elim0 i⟩
  refine ⟨Combine.relabel e.symm L,Combine.relabel e.symm U,Combine.relabel e.symm V,
    Combine.relabel e.symm R,fun x => ?_⟩
  have comp (t : State (Fin n)) : (t ∘ e.symm) ∘ Sum.inl = t := rfl
  have step (t : State (Fin n)) : (run (Combine.relabel e.symm L) (Combine.relabel e.symm U)
      (Combine.relabel e.symm V) (Combine.relabel e.symm R) t) ∘ e.symm =
        Sum.elim (F t) (t ∘ e.symm ∘ Sum.inr) := by
    rw [run,Combine.relabel_act,Combine.relabel_act,Combine.relabel_act,Combine.relabel_act,
      ← run,eq,comp]
    rfl
  exact funext fun i => congrFun (step x) (.inl i)

theorem DataFiveCost.five (h : DataFiveCost F g) (b : Nat) : Five F b := by
  obtain ⟨L,U,E,V,R,act,_⟩ := h
  let add := fun M : Layer (Fin n) => Combine.parallel M (empty : Layer (Fin b))
  refine ⟨add L,add U,add E,add V,add R,fun s => ?_⟩
  funext w
  cases w with
  | inl i =>
    change ((add R).act _ ∘ Sum.inl) i = F (s ∘ Sum.inl) i
    simp only [add,Combine.parallel_left,act]
  | inr j =>
    change ((add R).act _ ∘ Sum.inr) j = (s ∘ Sum.inr) j
    simp only [add,Combine.parallel_right,empty_act]

private theorem step {M : Layer (Fin n ⊕ Fin b)} (only : Only data M)
    (s : State (Fin n ⊕ Fin b)) :
    M.act s ∘ Sum.inl = (induced Sum.inl_injective M).act (s ∘ Sum.inl) := by
  have gates : (M.restrict data).gate = M.gate := by
    funext i j
    exact propext ⟨fun g => g.1,fun g => ⟨g,only g⟩⟩
  have same : M.restrict data = M := by
    generalize M.restrict data = N at gates ⊢
    cases M; cases N; simp_all
  exact (congrArg (fun A => (A : Layer (Fin n ⊕ Fin b)).act s ∘ Sum.inl) same.symm).trans
    (induced_act Sum.inl_injective M s)

/-- Count necessary wires at the very same gate cap as the input. -/
theorem FourCost.eliminate_at_cap (h : FourCost F b g) (need : ∀ j, FourCost F j g → k ≤ j) :
    ∃ c, DataFiveCost F c ∧ c + 3*k ≤ g := by
  obtain ⟨L,U,V,R,h,cap⟩ := h
  obtain ⟨f,i,eq,_⟩ := contract h
  obtain ⟨_,⟨P,Q,S,T,same,width,cost⟩,X,Y,Z,x,y,z,save,act⟩ := four_and_five_cost f i
  have lower := need _ (pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
    (same.symm ▸ f) (by rw [same]; exact eq) (cost.trans cap) width.le)
  let proj := fun M : Layer (Fin n ⊕ Fin b) => induced Sum.inl_injective M
  have le (M : Layer (Fin n ⊕ Fin b)) : (proj M).cost ≤ M.cost :=
    map_cost Sum.inl_injective fun _ _ t => t
  refine ⟨_,⟨proj (L.restrict data),proj X,proj Y,proj Z,proj (R.restrict data),
    ?_,le_rfl⟩,?_⟩
  · intro s
    let t : State (Fin n ⊕ Fin b) := Sum.elim s (fun _ => false)
    have out := eq t
    rw [act,step (restrict_only _ R),step z,step y,step x,step (restrict_only _ L)] at out
    exact out
  have proj_le := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (le (L.restrict data)) (le X)) (le Y)) (le Z)) (le (R.restrict data))
  omega

/-- Unconditional width requirements give a gate saving at every cap. -/
theorem FourCost.eliminate (h : FourCost F b g) (need : ∀ j, Four F j → k ≤ j) :
    ∃ c, DataFiveCost F c ∧ c + 3*k ≤ g :=
  h.eliminate_at_cap fun j a => need j a.four

theorem Four.five (h : Four F b) (j : Nat) : Five F j := by
  obtain ⟨L,U,V,R,eq⟩ := h
  have cost : FourCost F b (L.cost + U.cost + V.cost + R.cost) := ⟨_,_,_,_,eq,le_rfl⟩
  obtain ⟨_,d,_⟩ := cost.eliminate (fun _ _ => Nat.zero_le _)
  exact d.five j

end Q1Grover.Borrowed.Ambient
