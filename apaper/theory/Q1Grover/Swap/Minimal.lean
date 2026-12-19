import Q1Grover.Swap.Feasibility

/-! Exact minimal gate sets on the five-slot grid. Subsets here preserve
the ordered wire pair and the time of every retained gate. -/

namespace Q1Grover.Borrowed.Swap
open Layer Permutation
variable {W : Type} [LinearOrder W] {p : Equiv.Perm W} {L K : Word W}

def Minimal (p : Equiv.Perm W) (L : Word W) :=
  Works p L ∧ ∀ K, Works p K → Fits (actual L) K → Fits (actual K) L

private theorem used (s : Simple p L) {i : W} (lt : i < p i) :
    ∃ u : Timing, u.ordered ∧ ∀ r, Adj (L r) i (p i) ↔ r = u.a ∨ r = u.b ∨ r = u.c := by
  obtain ⟨u,t,z⟩ := s.2 i lt
  refine ⟨u,t,fun r => ?_⟩
  rw [Adj,(z r).1,(z r).2]
  cases h : u.first <;> simp [Timing.sends,h] <;> tauto

-- Three increasing visits to a wire use every one of three available slots.
private theorem full (s : Simple p L) (w : Works p K) (f : Fits (actual L) K)
    {i : W} (lt : i < p i) (r) (a : Adj (L r) i (p i)) : Adj (K r) i (p i) := by
  obtain ⟨u,t,z⟩ := used s lt
  have lift (b) (g : Adj (K b) i (p i)) :=
    (z b).mp (g.imp (f b _ _) (f b _ _))
  obtain ⟨j,k,l,jk,kl,x,y,v⟩ := visits (w.triple i lt.ne.symm)
  have h : r = j ∨ r = k ∨ r = l := by
    have := (z r).mp a
    have hj := lift j x
    have hk := lift k y
    have hl := lift l v
    unfold Timing.ordered at t
    omega
  rcases h with rfl|rfl|rfl <;> assumption

private theorem essential (s : Simple p L) (w : Works p K) (f : Fits (actual L) K) :
    Fits (actual K) L := by
  have inv := w.involutive
  intro r i j g
  have e := s.1 r _ _ g
  subst j
  have a : Adj (K r) i (p i) := by
    rcases lt_or_gt_of_ne (ne g) with lt|gt
    · exact full s w f lt r (.inl g)
    have lt : p i < p (p i) := by rw [inv]; exact gt
    have a := full s w f lt r (by rw [inv]; exact .inr g)
    rw [inv] at a
    exact a.symm
  exact a.resolve_right (fun u => (L r).separate g (f r _ _ u))

/-- Inclusion-minimal realizations are exactly the independent triples. -/
theorem minimal_iff (p : Equiv.Perm W) (L : Word W) :
    Minimal p L ↔ Function.Involutive p ∧ Simple p L := by
  constructor
  · rintro ⟨w,m⟩
    obtain ⟨K,s,u,f⟩ := extract w
    have rev := m K u f
    have iff (r i j) : (L r).gate i j ↔ (K r).gate i j := ⟨rev r i j,f r i j⟩
    refine ⟨w.involutive,fun r i j g => s.1 r i j (rev r i j g),?_⟩
    intro i lt
    obtain ⟨t,h,a⟩ := s.2 i lt
    exact ⟨t,h,fun r => ⟨(iff r _ _).trans (a r).1,(iff r _ _).trans (a r).2⟩⟩
  rintro ⟨inv,s⟩
  exact ⟨s.works inv,fun _ w f => essential s w f⟩

/-- Any constraint preserved by deleting gates, including any common cap
on a nonnegative weighted sum, may be tested just on the minimal schedules. -/
theorem resource_iff (p : Equiv.Perm W) (ok : Word W → Prop)
    (down : ∀ L K, Fits (actual L) K → ok L → ok K) :
    (∃ L, Works p L ∧ ok L) ↔ Function.Involutive p ∧ ∃ L, Simple p L ∧ ok L := by
  constructor
  · rintro ⟨L,w,b⟩
    obtain ⟨K,s,_,f⟩ := extract w
    exact ⟨w.involutive,K,s,down L K f b⟩
  rintro ⟨inv,L,s,b⟩
  exact ⟨L,s.works inv,b⟩

end Q1Grover.Borrowed.Swap
