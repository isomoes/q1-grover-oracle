import Q1Grover.Tradeoff.Lower
import Q1Grover.DirectSum.Short
import Q1Grover.DirectSum.Batch

/-! A target realizable in four layers on data alone, with one gate
saved by the first borrowed position. A two-wire summand increments
both optima by exactly one, even under unrestricted borrowing. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient DirectSum Combine

variable {n b c g : Nat} {F : State (Fin n) → State (Fin n)}

structure Curve (F : State (Fin n) → State (Fin n)) (c : Nat) : Prop where
  core : Core F
  depth : ∀ b, ¬Three F b
  cost : ∀ b g, FourCost F b g ↔ c ≤ g ∧ (b = 0 → c+1 ≤ g)

theorem Curve.gap (p : Curve F c) : Gap F c :=
  ⟨0,1,((p.cost 0 (c+1)).mpr (by omega)).four,(p.cost 1 c).mpr (by omega),
    fun h => Nat.not_succ_le_self _ (((p.cost 0 c).mp h).2 rfl)⟩

theorem Curve.exact (p : Curve F c) (b d : Nat) : Minimum.Within F b d ↔ 4 ≤ d := by
  constructor
  · intro h
    by_contra low
    exact p.depth b (Minimum.within_three.mp (h.mono (by omega)))
  intro le
  exact (Minimum.within_four.mpr ((p.cost b (c+1)).mpr (by omega)).four).mono le

theorem Curve.copies_cost (p : Curve F c) (k b g : Nat) :
    FourCost (copies k F) b g ↔ k*(c+1) - min k b ≤ g := by
  rw [staircase p.core (s := 1) p.cost, Nat.mul_add,Nat.mul_one,Nat.mul_one]
  omega

theorem Curve.five (p : Curve F c) :
    ∃ g, DataFiveCost F g ∧ g + 3 ≤ c := by
  have h := (p.cost 1 c).mpr (by omega)
  apply h.eliminate_at_cap (k := 1)
  intro j a
  by_contra low
  have := ((p.cost j c).mp a).2 (by omega)
  omega

theorem of_optima (cf : Core F) (plain : FourCost F 0 (c+1))
    (extra : FourCost F 1 c) (no : ¬FourCost F 0 c)
    (small : c ≤ (n+21)/2) (full : 3*(n/2) ≤ c) : Curve F c := by
  constructor
  · exact cf
  · intro b h
    have t := Minimum.short le_rfl (Minimum.within_three.mpr h)
    obtain ⟨L,U,V,act⟩ := Minimum.within_three.mp (t.within 0)
    have le (M : Layer (Fin n ⊕ Fin 0)) : M.cost ≤ n/2 := by
      have cap := Finset.card_le_univ (Width.busy M)
      rw [Width.busy_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at cap
      omega
    have z : (Layer.empty : Layer (Fin n ⊕ Fin 0)).cost = 0 := by
      simp [Layer.cost,Layer.edges,Layer.empty]
    have := le L
    have := le U
    have := le V
    exact no ⟨L,U,V,.empty,act,by omega⟩
  intro b g
  constructor
  · intro h
    by_cases low : g ≤ c
    · have gap : Gap F g := ⟨0,b,plain.four,h,fun a => no (a.weaken low)⟩
      have := gap.lower
      exact ⟨by omega,fun zero => (no (zero ▸ h.weaken low)).elim⟩
    omega
  rintro ⟨le,z⟩
  by_cases eq : b = 0
  · subst b; exact plain.weaken (z rfl)
  exact (extra.mono (by omega)).weaken le

variable {J : Type} [Fintype J] {G : State J → State J}

private theorem positive (cf : Core G) (j : J) (h : FourCost G b g) : 1 ≤ g := by
  obtain ⟨L,U,V,R,act,cost⟩ := h
  by_contra low
  have id (s : State J) : G s = s := by
    have a := act (Sum.elim s (fun _ => false))
    rw [run,Small.zero_act (by omega : R.cost = 0),Small.zero_act (by omega : V.cost = 0),
      Small.zero_act (by omega : U.cost = 0),Small.zero_act (by omega : L.cost = 0)] at a
    exact funext fun i => congrFun a.symm (.inl i)
  exact cf j ⟨fun s => congrFun (id s) j,id _⟩

private theorem unit_block : CostBlock 2 0 1 := by
  have h (b g) : FourCost (id : State (Fin 0) → State (Fin 0)) b g := by
    refine ⟨.empty,.empty,.empty,.empty,fun s => ?_,?_⟩
    · simp only [run,Layer.empty_act]
      funext w; cases w <;> rfl
    simp [Layer.cost,Layer.edges,Layer.empty]
  have z : CostBlock 0 0 0 :=
    ⟨Fin 0,inferInstance,id,Fintype.card_fin _,hard_iff.mpr
      ⟨fun i => Fin.elim0 i,fun b => iff_of_true (h b 0).four (Nat.zero_le b)⟩,h 0 0⟩
  exact z.pad_two

private theorem pad_cost (p : Curve F c) (cg : Core G) (u : FourCost G 0 1) (j : J)
    (b g : Nat) :
    FourCost (tensor F G) b g ↔ c+1 ≤ g ∧ (b = 0 → c+1+1 ≤ g) := by
  rw [budget_iff p.core cg]
  constructor
  · rintro ⟨x,y,m,k,width,price,f,q⟩
    have := (p.cost x m).mp f
    have := positive cg j q
    omega
  rintro ⟨base,zero⟩
  exact ⟨b,0,g-1,1,by omega,by omega,(p.cost b _).mpr (by omega),u⟩

/-- The original block cannot be realized in three layers, even with
another independent action on the remaining positions. -/
theorem Curve.obstruction (p : Curve F c) {W : Type} {e : Fin n → W}
    {L U V : Layer W} (inj : Function.Injective e)
    (act : ∀ s, run L U V .empty s ∘ e = F (s ∘ e))
    (pres : ∀ s, Clean (Set.range e) s → Clean (Set.range e) (run L U V .empty s)) : False :=
  p.depth 0 (Minimum.within_three.mp ((short_plain inj act pres).within 0))

theorem Curve.copies_depth (p : Curve F c) {k : Nat} (pos : 0 < k) (b : Nat) :
    Four (copies k F) b ∧
      ¬∃ L U V : Layer ((Fin k × Fin n) ⊕ Fin b), ∀ s,
        run L U V .empty s = Sum.elim (copies k F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  refine ⟨((p.copies_cost k b _).mpr le_rfl).four,?_⟩
  rintro ⟨L,U,V,a⟩
  let first : Fin k := ⟨0,pos⟩
  let e := fun i : Fin n => (Sum.inl (first,i) : (Fin k × Fin n) ⊕ Fin b)
  apply p.obstruction (e := e) (L := L) (U := U) (V := V)
    (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)
  · intro s; rw [a]; rfl
  intro s clean
  rw [a]
  rintro (⟨i,j⟩|w) out
  · have ne : first ≠ i := by rintro rfl; exact out ⟨j,rfl⟩
    have z : (fun l => s (.inl (i,l))) = fun _ => false := by
      funext l
      exact clean _ (fun ⟨_,h⟩ => ne (Prod.mk.inj (Sum.inl.inj h)).1)
    have lin := (Minimum.within_four.mpr
      ((p.cost 0 (c+1)).mpr (by omega)).four).linear.1
    have f0 := lin (fun _ => false) (fun _ => false)
    change F (fun _ => false) = _ at f0
    change F (fun l => s (.inl (i,l))) j = false
    rw [z]
    simpa [addBits] using congrFun f0 j
  exact clean _ out

/-- Keep the wire relabeling explicit, so that lower bounds for longer
deadlines can be transported along the very same construction. -/
theorem Curve.adjoin (p : Curve F c) (cg : Core G) (u : FourCost G 0 1)
    (j : J) (zero : G (fun _ => false) = fun _ => false)
    (t : Fin n ⊕ J ≃ Fin (n+2)) {H : State (Fin (n+2)) → State (Fin (n+2))}
    (eq : ∀ s, H s ∘ t = tensor F G (s ∘ t)) : Curve H (c+1) := by
  refine ⟨?_,?_,fun b g => (relabel_iff t eq).symm.trans (pad_cost p cg u j b g)⟩
  · intro i
    obtain ⟨i,rfl⟩ := t.surjective i
    exact (p.core.tensor cg).not_fixed t.injective eq i
  rintro b ⟨L,U,V,a⟩
  let e : Fin n → Fin (n+2) ⊕ Fin b := fun i => .inl (t (.inl i))
  apply p.obstruction (e := e) (L := L) (U := U) (V := V)
    (Sum.inl_injective.comp (t.injective.comp Sum.inl_injective))
  · intro s
    rw [a]
    exact funext fun i => congrFun (eq (s ∘ Sum.inl)) (.inl i)
  intro s clean
  rw [a]
  rintro (i|i) out
  · obtain ⟨i|i,rfl⟩ := t.surjective i
    · exact (out ⟨i,rfl⟩).elim
    have z : ((s ∘ Sum.inl) ∘ t) ∘ Sum.inr = fun _ => false := by
      funext k
      apply clean
      rintro ⟨v,g⟩
      exact nomatch t.injective (Sum.inl.inj g)
    exact (congrFun (eq (s ∘ Sum.inl)) (.inr i)).trans
      (congrFun ((congrArg G z).trans zero) i)
  exact clean _ out

theorem Curve.pad (p : Curve F c) :
    ∃ H : State (Fin (n+2)) → State (Fin (n+2)), Curve H (c+1) := by
  obtain ⟨J,fi,G,sz,h,u⟩ := unit_block
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let t : Fin n ⊕ J ≃ Fin (n+2) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,sz])
  exact ⟨fun s => tensor F G (s ∘ t) ∘ t.symm,
    p.adjoin (hard_iff.mp h).1 u j h.zero t (fun s => funext fun i => by simp)⟩

end Q1Grover.Borrowed.Tradeoff
