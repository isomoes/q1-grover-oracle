import Q1Grover.Projection.Charge
import Q1Grover.BorrowedTwoModel

/-! A certificate on the inverse transpose lower-bounds every realization.
The initial and final rows are respectively `pulse w` and `G (pulse w)`,
where `G` is a left inverse of the requested action. -/
namespace Q1Grover.Borrowed.Projection
open Minimum
noncomputable section

variable {W J : Type} {F G : State W → State W} {H : State J → State J}
  {m : Nat}

def Bound (F : State W → State W) (m : Nat) : Prop :=
  ∃ G : State W → State W, Function.LeftInverse G F ∧ G (blank W) = blank W ∧
    ∃ (A T : Type) (_ : Fintype A) (_ : Fintype T) (p : State W) (a : A → W)
      (z : T → State W), Certificate pulse (G ∘ pulse) p a z ∧
      m = Fintype.card A + Fintype.card T

private theorem undo_layers (ls : List (Layer W)) (s : State W) :
    applyLayers ls (applyLayers ls.reverse s) = s := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.reverse_cons,show applyLayers (ls.reverse ++ [l]) s =
      l.act (applyLayers ls.reverse s) by simp [applyLayers,List.foldl_append]]
    change applyLayers ls (l.act (l.act _)) = s
    rw [Layer.inv,ih]

private theorem coefficients (ls : List (Layer W)) {f : State W → Bool}
    (hf : LinearBit f) :
    applyLayers (ls.map Layer.dual) (f ∘ pulse) = (f ∘ applyLayers ls.reverse) ∘ pulse := by
  induction ls generalizing f with
  | nil => rfl
  | cons l ls ih =>
    change applyLayers (ls.map Layer.dual) (l.dual.act (f ∘ pulse)) = _
    rw [l.dual_coeff hf,ih (hf.pre l),List.reverse_cons]
    funext j
    simp [applyLayers,List.foldl_append]

theorem inverse_rows {ls : List (Layer W)} (inv : Function.LeftInverse G F)
    (act : ∀ s, applyLayers ls s = F s) :
    runRows (ls.map Layer.dual) pulse = G ∘ pulse := by
  funext w i
  have a : G (pulse w) = applyLayers ls.reverse (pulse w) := by
    have t := undo_layers ls (pulse w)
    rw [act] at t
    exact (congrArg G t.symm).trans (inv _)
  have eq : (fun j => pulse j i) = (fun s => s i) ∘ (pulse (W := W)) := rfl
  rw [Function.comp_apply,a,runRows,eq]
  exact congrFun (coefficients ls (f := fun s => s i) (fun _ _ => rfl)) w

theorem Bound.lower [Fintype W] (h : Bound F m) {ls : List (Layer W)}
    (act : ∀ s, applyLayers ls s = F s) : m ≤ price ls := by
  obtain ⟨G,inv,_,A,T,fa,ft,p,a,z,h,rfl⟩ := h
  have eq : price (ls.map Layer.dual) = price ls := by
    simp [price,List.map_map,Function.comp_def,Two.costDual]
  rw [← eq]
  exact h.lower (inverse_rows inv act)

theorem Bound.zero (F : State W → State W) (inv : Function.LeftInverse G F)
    (zero : G (blank W) = blank W) : Bound F 0 := by
  refine ⟨G,inv,zero,Fin 0,Fin 0,inferInstance,inferInstance,blank W,
    Fin.elim0,Fin.elim0,?_,by simp⟩
  constructor <;> intro i <;> exact Fin.elim0 i

theorem Bound.identity (W : Type) : Bound (id : State W → State W) 0 :=
  Bound.zero _ (G := id) (fun _ => rfl) rfl

private theorem rel_pulse (e : W ≃ J) (w : W) :
    pulse (e w) = pulse w ∘ e.symm := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  simp [pulse]

private theorem rel_proj (e : W ≃ J) (x y : State W) :
    project (x ∘ e.symm) (y ∘ e.symm) = project x y ∘ e.symm := rfl

theorem Bound.rename (h : Bound F m) (e : W ≃ J)
    (eq : ∀ s, H s ∘ e = F (s ∘ e)) : Bound H m := by
  obtain ⟨G,inv,zero,A,T,fa,ft,p,a,z,c,rfl⟩ := h
  let U := fun s => G (s ∘ e) ∘ e.symm
  have keep (i : W) : (U ∘ pulse) (e i) = (G ∘ pulse) i ∘ e.symm := by
    have step : pulse (e i) ∘ e = pulse i := by
      funext j; simp [rel_pulse]
    simp only [U,Function.comp_apply,step]
  have inj : Function.Injective (fun s : State W => s ∘ e.symm) :=
    e.symm.surjective.injective_comp_right
  refine ⟨U,?_,?_,A,T,fa,ft,p ∘ e.symm,e ∘ a,fun i => z i ∘ e.symm,?_,rfl⟩
  · intro s
    change G (H s ∘ e) ∘ e.symm = s
    rw [eq,inv _]
    funext i; simp
  · change G (blank W) ∘ e.symm = blank J
    rw [zero]; rfl
  refine ⟨e.injective.comp c.positions,?_,inj.comp c.distinct,?_,?_,?_,?_⟩
  · intro i
    rw [Function.comp_apply,keep,rel_pulse]
    exact fun u => c.changed i (inj u)
  · exact fun i t => c.nonzero i (inj t)
  · intro i w
    obtain ⟨j,rfl⟩ := e.surjective w
    rw [rel_pulse,rel_proj]
    exact fun t => c.missing i j (inj t)
  · intro i
    obtain ⟨j,t⟩ := c.occurs i
    refine ⟨e j,?_⟩
    rw [keep,rel_proj,t]
  intro i w
  obtain ⟨j,rfl⟩ := e.surjective w
  rw [keep,rel_proj,rel_pulse,rel_proj]
  intro t
  rw [c.origin i j (inj t)]
  rfl

end
end Q1Grover.Borrowed.Projection
