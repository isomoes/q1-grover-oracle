import Q1Grover.BorrowedCombineUpper

/-! Each component forces distinct outside wires even when the implementation
may connect the two components in any layer. -/

namespace Q1Grover.Borrowed.Combine

variable {I J W : Type} {k l : Nat} {F : State I → State I} {G : State J → State J}

/-- A coordinate fixed both as a row and as a column lies outside any
embedded block whose coordinates are all nontrivial. -/
theorem Hard.outside (f : Hard F k) {e : I → W} {H : State W → State W}
    (inj : Function.Injective e) (eq : ∀ s, H s ∘ e = F (s ∘ e))
    {w : W} (row : ∀ s, H s w = s w) (col : H (pulse w) = pulse w) :
    ¬∃ i, e i = w := by
  classical
  rintro ⟨i,rfl⟩
  apply f.nontrivial i
  · intro s
    let t : State W := fun v => if h : ∃ j, e j = v then s (Classical.choose h) else false
    have ext : t ∘ e = s := by
      funext j
      have h : ∃ j', e j' = e j := ⟨j,rfl⟩
      simp only [t,Function.comp_apply,dif_pos h,inj (Classical.choose_spec h)]
    have a := eq t
    rw [ext] at a
    exact (congrFun a i).symm.trans ((row t).trans (congrFun ext i))
  have pulse_eq : pulse (e i) ∘ e = pulse i := by
    funext j; simp [pulse,inj.eq_iff]
  have a := eq (pulse (e i))
  rw [col,pulse_eq] at a
  exact a.symm

theorem Hard.tensor_nontrivial (f : Hard F k) (g : Hard G l) (i : I ⊕ J)
    (row : ∀ s, tensor F G s i = s i) (col : tensor F G (pulse i) = pulse i) : False := by
  cases i with
  | inl i =>
    exact f.outside (H := tensor F G) Sum.inl_injective (fun _ => rfl) row col ⟨i,rfl⟩
  | inr i =>
    exact g.outside (H := tensor F G) Sum.inr_injective (fun _ => rfl) row col ⟨i,rfl⟩

/-- If the full block stays clean, the zero law on the other part
ensures that a state supported on just one part stays there. -/
private theorem clean_part {D : W → Prop} {a : I → W} {b : J → W}
    {H : State W → State W}
    (cover : ∀ w, D w ↔ (∃ i, a i = w) ∨ (∃ j, b j = w))
    (dis : ∀ i j, a i ≠ b j) (zero : G (fun _ => false) = fun _ => false)
    (eq : ∀ s, H s ∘ b = G (s ∘ b)) (pres : ∀ s, Clean D s → Clean D (H s))
    (s : State W) (hs : Clean (fun w => ∃ i, a i = w) s) :
    Clean (fun w => ∃ i, a i = w) (H s) := by
  intro w hw
  by_cases hd : D w
  · obtain ⟨j,rfl⟩ := ((cover w).mp hd).resolve_left hw
    have h : s ∘ b = fun _ => false :=
      funext fun j => hs _ fun ⟨i,e⟩ => dis i j e
    exact congrFun ((eq s).trans ((congrArg G h).trans zero)) j
  exact pres s (fun v hv => hs v fun h => hv ((cover v).mpr (.inl h))) w hd

private theorem neighbor {L : Layer W} {i j w : W}
    (a : L.gate i w ∨ L.gate w i) (b : L.gate j w ∨ L.gate w j) : i = j := by
  rcases a with a|a <;> rcases b with b|b
  · exact L.in_eq a b
  · exact (L.separate a b).elim
  · exact (L.separate b a).elim
  · exact L.out_eq a b

theorem Hard.tensor_lower (f : Hard F k) (g : Hard G l)
    {e : I ⊕ J → W} {L U V R : Layer W} (inj : Function.Injective e)
    (eq : ∀ s, run L U V R s ∘ e = tensor F G (s ∘ e))
    (pres : ∀ t, Clean (fun w => ∃ j, e j = w) t →
      Clean (fun w => ∃ j, e j = w) (run L U V R t)) :
    ∃ a : Fin (k + l) → W, Function.Injective a ∧ ∀ i,
      (¬∃ j, e j = a i) ∧ (∃ j, L.gate (e j) (a i) ∨ L.gate (a i) (e j)) ∧
      (∀ s, run L U V R s (a i) = s (a i)) ∧ run L U V R (pulse (a i)) = pulse (a i) := by
  let u : I → W := e ∘ Sum.inl
  let v : J → W := e ∘ Sum.inr
  have iu : Function.Injective u := inj.comp Sum.inl_injective
  have iv : Function.Injective v := inj.comp Sum.inr_injective
  have dis (i j) : u i ≠ v j := fun h => by cases inj h
  have cover (w) : (∃ i, e i = w) ↔ (∃ i, u i = w) ∨ (∃ j, v j = w) := by
    constructor
    · rintro ⟨i|j,h⟩
      · exact .inl ⟨i,h⟩
      · exact .inr ⟨j,h⟩
    rintro (⟨i,h⟩|⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩
  have left (s) : run L U V R s ∘ u = F (s ∘ u) :=
    funext fun i => congrFun (eq s) (.inl i)
  have right (s) : run L U V R s ∘ v = G (s ∘ v) :=
    funext fun j => congrFun (eq s) (.inr j)
  obtain ⟨a,ia,ha⟩ := f.lower iu left (clean_part cover dis g.zero right pres)
  obtain ⟨b,ib,hb⟩ := g.lower iv right (clean_part (fun w => (cover w).trans or_comm)
    (fun j i => (dis i j).symm) f.zero left pres)
  have apart (i j) : a i ≠ b j := by
    intro h
    obtain ⟨x,hx⟩ := (ha i).2.1
    obtain ⟨y,hy⟩ := (hb j).2.1
    rw [h] at hx
    exact dis x y (neighbor hx hy)
  have both : Function.Injective (Sum.elim a b) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (ia h)
    · exact (apart i j h).elim
    · exact (apart j i h.symm).elim
    · exact congrArg Sum.inr (ib h)
  let p : Fin (k + l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  refine ⟨Sum.elim a b ∘ p,both.comp p.injective,fun n => ?_⟩
  rw [Function.comp_apply]
  cases p n with
  | inl i =>
    obtain ⟨out,⟨x,hx⟩,row,col⟩ := ha i
    exact ⟨fun h => g.outside iv right row col (((cover _).mp h).resolve_left out),
      ⟨.inl x,hx⟩,row,col⟩
  | inr j =>
    obtain ⟨out,⟨y,hy⟩,row,col⟩ := hb j
    exact ⟨fun h => f.outside iu left row col (((cover _).mp h).resolve_right out),
      ⟨.inr y,hy⟩,row,col⟩

theorem Hard.add {F : State I → State I} {G : State J → State J}
    (f : Hard F k) (g : Hard G l) : Hard (tensor F G) (k + l) where
  zero := by
    funext i
    cases i with
    | inl i => exact congrFun f.zero i
    | inr j => exact congrFun g.zero j
  nontrivial := f.tensor_nontrivial g
  upper := f.parallel_upper g
  lower := f.tensor_lower g

end Q1Grover.Borrowed.Combine
