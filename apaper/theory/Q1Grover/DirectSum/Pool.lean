import Q1Grover.DirectSum.Budget

/-! Relabeling, including the conversion of independent identity positions
in the data into part of the same strict-return register. -/
namespace Q1Grover.Borrowed.DirectSum
open Ambient Combine Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
  {F : State I → State I} {G : State J → State J} {b c g : Nat}

private theorem move {p : I ⊕ Fin b ≃ J ⊕ Fin c}
    (h : ∀ s, Sum.elim (G (s ∘ Sum.inl)) (s ∘ Sum.inr) ∘ p =
      Sum.elim (F ((s ∘ p) ∘ Sum.inl)) ((s ∘ p) ∘ Sum.inr))
    (f : FourCost F b g) : FourCost G c g := by
  obtain ⟨l,u,v,r,act,cost⟩ := f
  refine ⟨relabel p l,relabel p u,relabel p v,relabel p r,fun s => ?_,by
    simpa only [relabel_cost] using cost⟩
  funext w
  obtain ⟨j,rfl⟩ := p.surjective w
  change (run _ _ _ _ s ∘ p) j = _
  rw [run,relabel_act,relabel_act,relabel_act,relabel_act,← run,act]
  exact congrFun (h s).symm j

theorem relabel_iff (p : I ≃ J) (h : ∀ s, G s ∘ p = F (s ∘ p)) :
    FourCost F b g ↔ FourCost G b g := by
  constructor
  · intro f
    have eq : (fun t => F (t ∘ p) ∘ p.symm) = G := by
      funext t i; simp [← h]
    exact eq ▸ f.rename p
  intro q
  have eq : (fun t => G (t ∘ p.symm) ∘ p) = F := by
    funext t
    rw [h,show (t ∘ p.symm) ∘ p = t by funext i; simp]
  exact eq ▸ q.rename p.symm

theorem identity_pool (F : State I → State I) (J : Type) [Fintype J] (b g : Nat) :
    FourCost (tensor F (id : State J → State J)) b g ↔
      FourCost F (Fintype.card J + b) g := by
  let q : J ⊕ Fin b ≃ Fin (Fintype.card J + b) :=
    (Equiv.sumCongr (Fintype.equivFin J) (Equiv.refl _)).trans finSumFinEquiv
  let p := (Equiv.sumAssoc I J (Fin b)).trans (Equiv.sumCongr (Equiv.refl _) q)
  constructor
  · apply move (p := p)
    intro s
    funext w
    rcases w with (i|j)|a <;> rfl
  apply move (p := p.symm)
  intro s
  funext w
  cases w with
  | inl i => rfl
  | inr j =>
    obtain ⟨i,rfl⟩ := q.surjective j
    have eq : p.symm (.inr (q i)) = (Equiv.sumAssoc I J (Fin b)).symm (.inr i) := by
      apply p.injective
      rw [p.apply_symm_apply]
      cases i <;> rfl
    simp only [Function.comp_apply,Sum.elim_inr,eq]
    cases i <;> rfl

abbrev Active (F : State I → State I) := {i : I // ¬Fixed F i}
abbrev Still (F : State I → State I) := {i : I // Fixed F i}
def partition (F : State I → State I) : Active F ⊕ Still F ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (Fixed F))

def lift (F : State I → State I) (x : State (Active F)) : State I :=
  Sum.elim x (fun _ => false) ∘ (partition F).symm

def focus (F : State I → State I) (x : State (Active F)) : State (Active F) :=
  F (lift F x) ∘ Subtype.val

omit [Fintype I] in
private theorem pick (x : State (Active F)) (i : Active F) : lift F x i.val = x i := by
  change lift F x (partition F (.inl i)) = _
  simp [lift]

variable (lin : ∀ x y, F (addBits x y) = addBits (F x) (F y))

include lin in
private theorem fixed_input (x : State I) (supp : ∀ i, x i = true → Fixed F i) :
    F x = x := by
  let part (a : Finset I) := fun i => if i ∈ a then x i else false
  have keep (a : Finset I) : F (part a) = part a := by
    induction a using Finset.induction_on with
    | empty =>
      funext i
      have z := lin (fun _ => false) (fun _ => false)
      change F (fun _ => false) = _ at z
      simpa [part,addBits] using congrFun z i
    | @insert i a hi ih =>
      cases h : x i
      · rw [show part (insert i a) = part a by
          funext j; by_cases e : j = i <;> simp [part,e,h],ih]
      have step : part (insert i a) = addBits (pulse i) (part a) := by
        funext j; by_cases e : j = i <;> simp [part,e,h,hi,addBits,pulse]
      rw [step,lin,ih,(supp i h).2]
  simpa [part] using keep Finset.univ

include lin in
theorem focus_eq (s : State I) :
    F s ∘ Subtype.val = focus F (s ∘ Subtype.val) := by
  let t := lift F (s ∘ Subtype.val)
  have eq := fixed_input lin (addBits s t) (by
    intro i hit
    by_contra h
    have v : t i = s i := pick (s ∘ Subtype.val) (⟨i,h⟩ : Active F)
    simp [addBits,v] at hit)
  rw [lin] at eq
  funext i
  have v : t i.val = s i.val := pick (s ∘ Subtype.val) i
  change F s i.val = F t i.val
  have z := congrFun eq i.val
  simpa [addBits,v] using z

include lin in
theorem focus_core : Core (focus F) := by
  intro i fix
  apply i.property
  constructor
  · intro s
    exact (congrFun (focus_eq lin s) i).trans (fix.1 _)
  funext j
  by_cases h : Fixed F j
  · exact h.1 _
  have eq : pulse i.val ∘ (Subtype.val : Active F → I) = pulse i := by
    funext r; simp [pulse,Subtype.ext_iff]
  have col := focus_eq lin (pulse i.val)
  rw [eq,fix.2] at col
  exact congrFun (col.trans eq.symm) ⟨j,h⟩

include lin in
/-- The removed positions may be freely distributed, even if originally
declared to be data. Both assertions in `Fixed` are essential. -/
theorem remove_identities (b g : Nat) :
    FourCost F b g ↔ FourCost (focus F) (Fintype.card (Still F) + b) g := by
  rw [← identity_pool]
  symm
  apply relabel_iff (partition F)
  intro s
  funext w
  rcases w with i|j
  · exact congrFun (focus_eq lin s) i
  exact j.property.1 _

end
end Q1Grover.Borrowed.DirectSum
