import Q1Grover.Projection.Dual
import Q1Grover.DirectSum.Batch

/-! Direct sums of projected lower bounds. No restriction on cross-block
gates at intermediate times is needed. Only the final action is factored. -/
namespace Q1Grover.Borrowed.Projection
open Combine DirectSum
noncomputable section

variable {I J A B S T : Type} {F U : State I → State I} {G V : State J → State J}
  {a : A → I} {b : B → J} {p : State I} {q : State J} {z : S → State I} {t : T → State J}
  {m n : Nat}

private def left (J : Type) (s : State I) : State (I ⊕ J) := Sum.elim s (blank J)
private def right (I : Type) (s : State J) : State (I ⊕ J) := Sum.elim (blank I) s

private theorem linj : Function.Injective (left (I := I) J) :=
  fun _ _ eq => funext fun i => congrFun eq (.inl i)

private theorem rinj : Function.Injective (right (J := J) I) :=
  fun _ _ eq => funext fun i => congrFun eq (.inr i)

private theorem separate {x : State I} {y : State J} (h : x ≠ blank I) :
    left J x ≠ right I y := fun eq => h (funext fun i => congrFun eq (.inl i))

private theorem separate' {x : State I} {y : State J} (h : y ≠ blank J) :
    right I y ≠ left J x := fun eq => h (funext fun i => congrFun eq (.inr i))

private theorem first (i : I) : pulse (Sum.inl i : I ⊕ J) = left J (pulse i) := by
  funext w; cases w <;> simp [pulse,left,blank]

private theorem second (j : J) : pulse (Sum.inr j : I ⊕ J) = right I (pulse j) := by
  funext w; cases w <;> simp [pulse,right,blank]

private theorem proj_left (p : State I) (q : State J) (x : State I) :
    project (Sum.elim p q) (left J x) = left J (project p x) := by
  funext w; cases w <;> simp [project,left,blank]

private theorem proj_right (p : State I) (q : State J) (x : State J) :
    project (Sum.elim p q) (right I x) = right I (project q x) := by
  funext w; cases w <;> simp [project,right,blank]

private theorem blank_left : left J (blank I) = blank (I ⊕ J) := by
  funext w; cases w <;> rfl

private theorem blank_right : right I (blank J) = blank (I ⊕ J) := by
  funext w; cases w <;> rfl

private theorem combined (h : Certificate pulse (U ∘ pulse) p a z)
    (g : Certificate pulse (V ∘ pulse) q b t)
    (xz : U (blank I) = blank I) (yz : V (blank J) = blank J) :
    Certificate pulse (tensor U V ∘ pulse) (Sum.elim p q) (Sum.map a b)
      (Sum.elim (left J ∘ z) (right I ∘ t)) := by
  have l (i : I) : (tensor U V ∘ pulse) (.inl i) = left J ((U ∘ pulse) i) := by
    rw [Function.comp_apply,first]
    change Sum.elim _ (V (blank J)) = _
    rw [yz]; rfl
  have r (j : J) : (tensor U V ∘ pulse) (.inr j) = right I ((V ∘ pulse) j) := by
    rw [Function.comp_apply,second]
    change Sum.elim (U (blank I)) _ = _
    rw [xz]; rfl
  constructor
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h.positions (Sum.inl.inj e))
    · exact nomatch e
    · exact nomatch e
    exact congrArg Sum.inr (g.positions (Sum.inr.inj e))
  · rintro (i|i)
    · change pulse (.inl (a i)) ≠ (tensor U V ∘ pulse) (.inl (a i))
      rw [l,first]
      exact fun e => h.changed i (linj e)
    change pulse (.inr (b i)) ≠ (tensor U V ∘ pulse) (.inr (b i))
    rw [r,second]
    exact fun e => g.changed i (rinj e)
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h.distinct (linj e))
    · exact (separate (h.nonzero i) e).elim
    · exact (separate' (g.nonzero i) e).elim
    exact congrArg Sum.inr (g.distinct (rinj e))
  · rintro (i|i) e
    · exact h.nonzero i (linj (e.trans blank_left.symm))
    exact g.nonzero i (rinj (e.trans blank_right.symm))
  · rintro (i|i) (j|j) <;> simp only [first,second,proj_left,proj_right,
      Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
    · exact fun e => h.missing i j (linj e)
    · exact (separate (h.nonzero i)).symm
    · exact (separate' (g.nonzero i)).symm
    exact fun e => g.missing i j (rinj e)
  · rintro (i|i)
    · obtain ⟨j,e⟩ := h.occurs i
      refine ⟨.inl j,?_⟩
      rw [l,proj_left,e]; rfl
    obtain ⟨j,e⟩ := g.occurs i
    refine ⟨.inr j,?_⟩
    rw [r,proj_right,e]; rfl
  rintro (i|i) (j|j) <;> simp only [l,r,first,second,proj_left,proj_right,
    Sum.elim_inl,Sum.elim_inr] <;> intro e
  · rw [h.origin i j (linj e),blank_left]
  · exact (separate (h.nonzero i) e.symm).elim
  · exact (separate' (g.nonzero i) e.symm).elim
  rw [g.origin i j (rinj e),blank_right]

theorem Bound.add (h : Bound F m) (g : Bound G n) : Bound (tensor F G) (m+n) := by
  obtain ⟨U,hu,xz,A,S,fa,fs,p,a,z,h,rfl⟩ := h
  obtain ⟨V,hv,yz,B,T,fb,ft,q,b,t,g,rfl⟩ := g
  refine ⟨tensor U V,?_,?_,A ⊕ B,S ⊕ T,inferInstance,inferInstance,_,_,_,
    combined h g xz yz,?_⟩
  · intro s
    change Sum.elim (U (F (s ∘ Sum.inl))) (V (G (s ∘ Sum.inr))) = s
    rw [hu _,hv _]
    funext w; cases w <;> rfl
  · change Sum.elim (U (blank I)) (V (blank J)) = _
    rw [xz,yz]; exact blank_left
  rw [Fintype.card_sum,Fintype.card_sum]
  omega

theorem Bound.extend (h : Bound F m) (J : Type) :
    Bound (tensor F (id : State J → State J)) m := h.add (Bound.identity J)

theorem Bound.repeat (h : Bound F m) (k : Nat) :
    Bound (copies k F) (k*m) := by
  induction k with
  | zero =>
    have eq : copies 0 F = id := by funext s w; exact Fin.elim0 w.1
    rw [eq,Nat.zero_mul]
    exact Bound.identity _
  | succ k ih =>
    let e : I ⊕ (Fin k × I) ≃ (Fin (k+1) × I) := {
      toFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
      invFun := fun x => Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
      left_inv := by rintro (i|⟨i,j⟩) <;> simp
      right_inv := by rintro ⟨i,j⟩; cases i using Fin.cases <;> simp }
    rw [Nat.succ_mul,Nat.add_comm (k*m) m]
    apply (h.add ih).rename e
    intro s
    funext i; cases i <;> rfl

end
end Q1Grover.Borrowed.Projection
