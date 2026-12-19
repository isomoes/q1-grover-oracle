import Q1Grover.BorrowedDual

/-! Two successive antiparallel gates form an isolated component of
the two matchings. Factor them into a swap on the input and one gate. -/

namespace Q1Grover.Borrowed.Permutation
open Layer
variable {W : Type} {A B : Layer W} {i j k : W} {s : Equiv.Perm W}

def Reduced (A B : Layer W) := ∀ ⦃i j⦄, A.gate i j → ¬ B.gate j i

theorem Reduced.dual (r : Reduced A B) : Reduced A.dual B.dual :=
  fun _ _ a b => r a b

def Adj (A : Layer W) (i j : W) := A.gate i j ∨ A.gate j i

theorem Adj.unique (h : Adj A i j) (g : Adj A i k) : j = k := by
  rcases h with a|a <;> rcases g with b|b
  · exact A.out_eq a b
  · exact (A.separate b a).elim
  · exact (A.separate a b).elim
  · exact A.in_eq a b

def Isolated (A B : Layer W) (i j : W) := Adj A i j ∧ B.Idle i ∧ B.Idle j

theorem Isolated.dual (h : Isolated A B i j) : Isolated A.dual B.dual i j :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

def Marks (A B : Layer W) (s : Equiv.Perm W) :=
  ∀ i, s i ≠ i → Isolated A B i (s i)

private def Turn (A B : Layer W) (i j : W) :=
  (A.gate i j ∧ B.gate j i) ∨ (A.gate j i ∧ B.gate i j)

private theorem Turn.left (h : Turn A B i j) : Adj A i j :=
  h.imp And.left And.left

private theorem Turn.right (h : Turn A B i j) : Adj B i j :=
  (h.imp And.right And.right).symm

private theorem turns (A B : Layer W) :
    ∃ s : Equiv.Perm W, Function.Involutive s ∧
      (∀ i, s i ≠ i → Turn A B i (s i)) ∧ ∀ i j, Turn A B i j → s i = j := by
  classical
  let f (i : W) := if h : ∃ j, Turn A B i j then h.choose else i
  have eq (i j) (h : Turn A B i j) : f i = j := by
    have e : ∃ k, Turn A B i k := ⟨j,h⟩
    rw [show f i = e.choose by simp [f,e]]
    exact e.choose_spec.left.unique h.left
  have move (i) (h : f i ≠ i) : Turn A B i (f i) := by
    by_cases e : ∃ j, Turn A B i j
    · obtain ⟨j,u⟩ := e
      rw [eq i j u]
      exact u
    exact (h (by simp [f,e])).elim
  have inv : Function.Involutive f := by
    intro i
    by_cases e : f i = i
    · rw [e,e]
    exact eq _ _ (move i e).symm
  exact ⟨⟨f,f,inv,inv⟩,inv,move,eq⟩

private def rest (A B : Layer W) := B.filter fun i j => ¬ A.gate j i

private theorem idle_pair (a : A.gate i j) (b : B.gate j i) :
    (rest A B).Idle i ∧ (rest A B).Idle j := by
  refine ⟨⟨fun ⟨_,h⟩ => B.separate b h.1,?_⟩,⟨?_,fun ⟨_,h⟩ => B.separate h.1 b⟩⟩
  · rintro ⟨k,h⟩
    cases B.in_eq h.1 b
    exact h.2 a
  rintro ⟨k,h⟩
  cases B.out_eq h.1 b
  exact h.2 a

private theorem fixed_neighbour (inv : Function.Involutive s) (fix : s i = i)
    (m : ∀ k, s k ≠ k → Adj A k (s k)) (g : A.gate j i) : s j = j := by
  by_contra ne
  have e := (m j ne).unique (.inl g)
  exact Layer.ne g ((inv j).symm.trans ((congrArg s e).trans fix))

private theorem factor (inv : Function.Involutive s)
    (move : ∀ i, s i ≠ i → Turn A B i (s i)) (turn : ∀ i j, Turn A B i j → s i = j)
    (x : State W) : B.act (A.act x) = (rest A B).act (A.act (x ∘ s)) := by
  have fixed (i) (f : s i = i) : A.act (x ∘ s) i = A.act x i := by
    by_cases t : A.Target i
    · obtain ⟨j,g⟩ := t
      rw [hit g,hit g]
      simp only [Function.comp_apply,f,fixed_neighbour inv f (fun k h => (move k h).left) g]
    rw [keep t,keep t,Function.comp_apply,f]
  funext i
  by_cases f : s i = i
  · by_cases t : B.Target i
    · obtain ⟨j,g⟩ := t
      have h : (rest A B).gate j i := ⟨g,fun a =>
        Layer.ne a (f.symm.trans (turn _ _ (.inl ⟨a,g⟩)))⟩
      rw [hit g,hit h,fixed i f,fixed j (fixed_neighbour inv f (fun k u => (move k u).right) g)]
    rw [keep t,keep (show ¬(rest A B).Target i from fun ⟨k,h⟩ => t ⟨k,h.1⟩),fixed i f]
  rcases move i f with ⟨a,b⟩|⟨a,b⟩
  · rw [hit b,ctrl a,hit a,keep (idle_pair a b).1.2,ctrl a]
    simp only [Function.comp_apply]
    cases x i <;> cases x (s i) <;> rfl
  rw [ctrl b,hit a,keep (idle_pair a b).2.2,hit a]
  simp only [Function.comp_apply, inv i, Bool.xor_comm]

/-- The swap is confined to isolated single gates in the reduced pair.
Same-direction repetitions may stay; nothing requires a shortest circuit. -/
theorem strip (A B : Layer W) :
    ∃ (U : Layer W) (s : Equiv.Perm W), Reduced A U ∧ Function.Involutive s ∧
      Marks A U s ∧ ∀ x, B.act (A.act x) = U.act (A.act (x ∘ s)) := by
  obtain ⟨s,inv,move,turn⟩ := turns A B
  refine ⟨rest A B,s,fun _ _ a h => h.2 a,inv,?_,factor inv move turn⟩
  intro i ne
  have h := move i ne
  refine ⟨h.left,?_⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact idle_pair a b
  exact (idle_pair a b).symm

end Q1Grover.Borrowed.Permutation
