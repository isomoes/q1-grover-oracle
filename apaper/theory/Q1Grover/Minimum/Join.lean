import Q1Grover.Minimum.Projection

/-! Soundness of the finite test. A middle gate can only change one
direction at a site. Its contribution is present on both sides, since
the wire sending it keeps that mask through the middle layer. -/
namespace Q1Grover.Borrowed.Minimum
open Probe Port
open Cut (Mask push push_keep push_hit)

variable {n : Nat} {x y : Board n} {l r p q : Profile n}
  {W : Type} {e : Fin n → W} {L R E : Layer W} {a b c d : Mask W}

private theorem loose_sum (x : Board n) (get : Row → Nat) (i j : Fin n) :
    (loose x get).testBit (get (x i) ^^^ get (x j)) = true := by
  rw [loose,Nat.testBit_or,Bool.or_eq_true]
  right
  apply bit_union (show i ∈ sites from List.mem_finRange i)
  rw [Nat.testBit_or,Bool.or_eq_true]
  exact .inr (bit_union (f := fun k => 2 ^ (get (x i) ^^^ get (x k)))
    (show j ∈ sites from List.mem_finRange j) Nat.testBit_two_pow_self)

private theorem loose_one (x : Board n) (get : Row → Nat) (i : Fin n) :
    (loose x get).testBit (get (x i)) = true := by
  rw [loose,Nat.testBit_or,Bool.or_eq_true]
  right
  apply bit_union (show i ∈ sites from List.mem_finRange i)
  rw [Nat.testBit_or,Bool.or_eq_true]
  exact .inl Nat.testBit_two_pow_self

private theorem relaxed {v : Nat} {get : Row → Nat}
    (dir : get = Prod.fst ∨ get = Prod.snd)
    (test : accepts x l p get v = true) : (loose x get).testBit v = true := by
  simp only [accepts,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at test
  rcases test with rfl | ⟨i,_,(rfl|rfl)|⟨_,j,_,rfl⟩⟩
  · simp [loose]
  · exact loose_one _ _ _
  · unfold after
    rcases dir with rfl | rfl <;> cases p i <;>
      first | exact loose_one _ _ _ | exact loose_sum _ _ _ _
  exact loose_sum _ _ _ _

private theorem contribution {get : Row → Nat}
    (m : push E a = c) (left : ∀ w, accepts x l p get (a w) = true)
    (right : ∀ w, accepts y r q get (c w) = true) (w : W) :
    accepts x l p get (a w ^^^ c w) = true ∧ accepts y r q get (a w ^^^ c w) = true := by
  subst c
  by_cases h : E.Target w
  · obtain ⟨v,g⟩ := h
    rw [push_hit g,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    exact ⟨left v,by simpa only [push_keep (Layer.not_target g)] using right v⟩
  rw [push_keep h,Nat.xor_self]
  exact ⟨accepts_zero _ _ _ _,accepts_zero _ _ _ _⟩

private theorem join_at (left : Half e L x l p a b) (right : Half e R y r q c d)
    (m : push E a = c) (t : push E.dual b = d) (i : Fin n) :
    let u := after x p i
    let v := after y q i
    unchanged u v (bounds x) (bounds y) = true ∧
      (supportedDiff x l p (delta u v) && supportedDiff y r q (delta u v)) = true := by
  have hf := contribution m left.primal right.primal (e i)
  have hh := contribution t left.dual right.dual (e i)
  have same : a (e i) = c (e i) ∨ b (e i) = d (e i) := by
    by_cases ts : E.Target (e i)
    · obtain ⟨_,g⟩ := ts
      exact .inr (by rw [← t,push_keep (show ¬E.dual.Target (e i) from Layer.not_source g)])
    exact .inl (by rw [← m,push_keep ts])
  rw [left.cut,right.cut]
  simp only [unchanged,bounds,supportedDiff,delta,view,hf.1,hf.2,hh.1,hh.2,
    relaxed (.inl rfl) hf.1,relaxed (.inl rfl) hf.2,relaxed (.inr rfl) hh.1,
    relaxed (.inr rfl) hh.2,Bool.and_true,Bool.or_eq_true,beq_iff_eq]
  exact ⟨same,trivial⟩

private theorem attach_ok {t : Profile n} {js : List (Fin n)}
    (a : Allowed x l p) (ht : ∀ j ∈ js, t j = p j) (i : Fin n) :
    attach x l t i (p i) js = true := by
  simp only [attach,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.all_eq_true]
  refine ⟨a i i,fun j h => ?_⟩
  rw [after,ht j h]
  exact ⟨a i j,a j i⟩

private theorem extend_ok {ds : Pairs n} (lp : Allowed x l p) (rq : Allowed y r q)
    (h : ∀ i, (p i,q i) ∈ ds i) : (p,q) ∈ extend x y l r ds sites.reverse := by
  have build (js : List (Fin n)) : ∃ t ∈ extend x y l r ds js,
      (∀ i ∈ js, t.1 i = p i) ∧ (∀ i ∈ js, t.2 i = q i) := by
    induction js with
    | nil => exact ⟨_,List.mem_cons_self,by simp,by simp⟩
    | cons i js ih =>
      obtain ⟨⟨s,t⟩,m,eq1,eq2⟩ := ih
      refine ⟨(insert s i (p i),insert t i (q i)),
        List.mem_flatMap.mpr ⟨(s,t),m,List.mem_map.mpr ⟨(p i,q i),
          List.mem_filter.mpr ⟨h i,?_⟩,rfl⟩⟩,?_,?_⟩
      · rw [Bool.and_eq_true]
        exact ⟨attach_ok lp eq1 i,attach_ok rq eq2 i⟩
      · intro j hj
        by_cases ji : j = i
        · simp [insert,ji]
        simpa [insert,ji] using eq1 j ((List.mem_cons.mp hj).resolve_left ji)
      intro j hj
      by_cases ji : j = i
      · simp [insert,ji]
      simpa [insert,ji] using eq2 j ((List.mem_cons.mp hj).resolve_left ji)
  obtain ⟨t,m,eq1,eq2⟩ := build sites.reverse
  have all (i : Fin n) : i ∈ sites.reverse := List.mem_reverse.mpr (List.mem_finRange i)
  have eq : t = (p,q) := Prod.ext (funext fun i => eq1 i (all i)) (funext fun i => eq2 i (all i))
  exact eq ▸ m

/-- Every real pair of half-circuits connected by one matching survives
the enumeration. This implication uses neither cardinalities nor search
data generated outside the proof. -/
theorem survives (left : Half e L x l p a b) (right : Half e R y r q c d)
    (m : push E a = c) (t : push E.dual b = d) : reject x y l r ≠ true := by
  have each (i : Fin n) := join_at left right m t i
  have ds (i : Fin n) : (p i,q i) ∈ options x y i := List.mem_flatMap.mpr
    ⟨_,mem_ports _,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem_ports _,(each i).1⟩,rfl⟩⟩
  have ok : supportedBoth x y l r p q = true := by
    rw [supportedBoth,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨left.unique,right.unique⟩,List.all_eq_true.mpr fun i _ => (each i).2⟩
  intro bad
  rw [reject,Bool.or_eq_true] at bad
  rcases bad with empty|all
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp empty
    have mem := ds i
    simp [List.isEmpty_iff.mp hi] at mem
  have no := List.all_eq_true.mp all _ (extend_ok left.valid right.valid ds)
  simp [ok] at no

theorem blocked {z : Board n} (test : check z = true)
    (left : Half e L (after start l) l p a b) (right : Half e R (after z r) r q c d)
    (m : push E a = c) (t : push E.dual b = d) : False :=
  survives left right m t
    (List.all_eq_true.mp (List.all_eq_true.mp test _ (grow_complete left.desc
      (initial_fits left.desc))) _ (grow_complete right.desc (initial_fits right.desc)))

end Q1Grover.Borrowed.Minimum
