import Q1Grover.Swap.Schedule

/-! Exact synthesis with a different set of allowed directed gates at
each of five slots. To impose a shorter deadline, prohibit all later gates. -/

namespace Q1Grover.Borrowed.Swap
open Permutation
variable {W V : Type} {p : Equiv.Perm W} {L : Word W} {R S : Slots W} {i j : W}

def actual (L : Word W) : Slots W := fun t => (L t).gate

theorem Works.triple (w : Works p L) (i : W) (m : p i ≠ i) :
    Triple (actual L) i (p i) := by
  have eq : actual L = edges (L 0) (L 1) (L 2) (L 3) (L 4) := by
    funext t
    fin_cases t <;> rfl
  rw [eq]
  exact traces _ _ _ _ _ p w i m

theorem visits (h : Triple (actual L) i j) :
    ∃ a b c : Fin 5, a < b ∧ b < c ∧ Adj (L a) i j ∧ Adj (L b) i j ∧ Adj (L c) i j := by
  rcases h with ⟨a,b,c,x,y,f,g,h⟩|⟨a,b,c,x,y,f,g,h⟩
  · exact ⟨a,b,c,x,y,.inl f,.inr g,.inl h⟩
  exact ⟨a,b,c,x,y,.inr f,.inl g,.inr h⟩

-- A second proof of the depth obstruction: two triples involving the
-- same wire have a common time, so their other endpoints must coincide.
theorem Works.involutive (w : Works p L) : Function.Involutive p := by
  intro i
  by_cases d : p i = i
  · rw [d,d]
  obtain ⟨a,b,c,ab,bc,f,g,h⟩ := visits (w.triple i d).symm
  obtain ⟨u,v,r,uv,vr,k,l,m⟩ := visits (w.triple (p i) (fun e => d (p.injective e)))
  have common : ∀ a b c u v r : Fin 5, a < b → b < c → u < v → v < r →
      (u = a ∨ u = b ∨ u = c) ∨ (v = a ∨ v = b ∨ v = c) ∨ (r = a ∨ r = b ∨ r = c) :=
    by decide +kernel
  have eq (s) (z : Adj (L s) (p i) (p (p i))) (t : s = a ∨ s = b ∨ s = c) :
      p (p i) = i := by
    apply z.unique
    rcases t with rfl|rfl|rfl <;> assumption
  rcases common a b c u v r ab bc uv vr with t|t|t
  · exact eq u k t
  · exact eq v l t
  exact eq r m t

private theorem lift_directed (f : ∀ t i j, R t i j → S t i j)
    (h : Directed R i j) : Directed S i j := by
  obtain ⟨a,b,c,x,y,u,v,w⟩ := h
  exact ⟨a,b,c,x,y,f _ _ _ u,f _ _ _ v,f _ _ _ w⟩

theorem necessary (h : Feasible p R) :
    Function.Involutive p ∧ ∀ i, p i ≠ i → Triple R i (p i) := by
  obtain ⟨l,w,f⟩ := h
  have map : ∀ r i j, actual l r i j → R r i j := f
  exact ⟨w.involutive,fun i n => (w.triple i n).imp
    (lift_directed map) (lift_directed map)⟩

variable [LinearOrder W]

/-- Delete gates without changing any retained gate's endpoints, direction
or time. The resulting word has exactly three gates on each swapped pair. -/
theorem extract (w : Works p L) : ∃ K, Simple p K ∧ Works p K ∧ Fits (actual L) K := by
  obtain ⟨k,h,f⟩ := assemble w.involutive (fun i lt => w.triple i lt.ne.symm)
  exact ⟨k,h,h.works w.involutive,f⟩

/-- The exact criterion for arbitrary directed permissions in up to five slots. -/
theorem temporal_iff (p : Equiv.Perm W) (R : Slots W) :
    Feasible p R ↔ Function.Involutive p ∧ ∀ i, p i ≠ i → Triple R i (p i) := by
  refine ⟨necessary,?_⟩
  rintro ⟨inv,h⟩
  obtain ⟨k,s,f⟩ := assemble inv (fun i lt => h i lt.ne.symm)
  exact ⟨k,s.works inv,f⟩

/-- Quantifying over both ends requires both directions on a static graph. -/
theorem static_iff (p : Equiv.Perm W) (G : W → W → Prop) :
    Feasible p (fun _ => G) ↔ Function.Involutive p ∧ ∀ i, p i ≠ i → G i (p i) := by
  rw [temporal_iff]
  constructor
  · rintro ⟨inv,h⟩
    refine ⟨inv,fun i m => ?_⟩
    rcases h i m with ⟨_,_,_,_,_,u,_,_⟩ | ⟨_,_,_,_,_,_,u,_⟩ <;> exact u
  rintro ⟨inv,h⟩
  refine ⟨inv,fun i m => .inl ⟨0,1,2,by decide,by decide,h i m,?_,h i m⟩⟩
  have g := h (p i) (fun a => m (p.injective a))
  rwa [inv] at g

/-- Adding any fixed points, with unrestricted choice of new incident
edges, does not enlarge feasibility on the old positions. -/
theorem extension [LinearOrder V] (e : W → V) (inj : Function.Injective e)
    (p : Equiv.Perm W) (u : Equiv.Perm V) (inside : ∀ i, u (e i) = e (p i))
    (outside : ∀ v, (¬ ∃ i, e i = v) → u v = v) (R : Slots V) :
    Feasible u R ↔ Feasible p (fun t i j => R t (e i) (e j)) := by
  rw [temporal_iff,temporal_iff]
  constructor
  · rintro ⟨inv,h⟩
    constructor
    · intro i
      apply inj
      rw [← inside,← inside,inv]
    intro i m
    have z := h (e i) (fun a => m (inj ((inside i).symm.trans a)))
    rw [inside] at z
    exact z
  rintro ⟨inv,h⟩
  constructor
  · intro v
    by_cases a : ∃ i, e i = v
    · obtain ⟨i,rfl⟩ := a
      rw [inside,inside,inv]
    rw [outside v a,outside v a]
  intro v m
  by_cases a : ∃ i, e i = v
  · obtain ⟨i,rfl⟩ := a
    rw [inside] at m ⊢
    exact h i (fun z => m (congrArg e z))
  exact (m (outside v a)).elim

end Q1Grover.Borrowed.Swap
