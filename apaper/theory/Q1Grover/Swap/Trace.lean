import Q1Grover.Swap.End

/-! Recover three alternating gates on the original pair, in the original
slots. No gate-optimality, graph, or finiteness assumption is needed. -/

namespace Q1Grover.Borrowed.Swap
open Layer Permutation
variable {W : Type} {A B C D E U V : Layer W} {s t q p : Equiv.Perm W} {i j : W}

abbrev Slots (W : Type) := Fin 5 → W → W → Prop

def Directed (R : Slots W) (i j : W) :=
  ∃ a b c : Fin 5, a < b ∧ b < c ∧ R a i j ∧ R b j i ∧ R c i j

def Triple (R : Slots W) (i j : W) := Directed R i j ∨ Directed R j i

def edges (A B C E D : Layer W) : Slots W :=
  fun r => (BorrowedExample.five A B C E D r).gate

-- An end transposition and a third gate in one of the other three slots.
private def Starts (A B C E D : Layer W) (i j : W) :=
  A.gate i j ∧ B.gate j i ∧ (C.gate i j ∨ D.gate i j ∨ E.gate i j)

private theorem early (h : Starts A B C E D i j) : Directed (edges A B C E D) i j := by
  rcases h with ⟨a,b,c|c|c⟩
  · exact ⟨0,1,2,by decide,by decide,a,b,c⟩
  · exact ⟨0,1,4,by decide,by decide,a,b,c⟩
  · exact ⟨0,1,3,by decide,by decide,a,b,c⟩

private theorem late (h : Starts D E C B A i j) : Directed (edges A B C E D) i j := by
  rcases h with ⟨a,b,c|c|c⟩
  · exact ⟨2,3,4,by decide,by decide,c,b,a⟩
  · exact ⟨0,3,4,by decide,by decide,c,b,a⟩
  · exact ⟨1,3,4,by decide,by decide,c,b,a⟩

private theorem middle (a : A.gate i j ∨ B.gate i j) (b : C.gate j i)
    (c : D.gate i j ∨ E.gate i j) : Directed (edges A B C E D) i j := by
  rcases a with a|a <;> rcases c with c|c
  · exact ⟨0,2,4,by decide,by decide,a,b,c⟩
  · exact ⟨0,2,3,by decide,by decide,a,b,c⟩
  · exact ⟨1,2,4,by decide,by decide,a,b,c⟩
  · exact ⟨1,2,3,by decide,by decide,a,b,c⟩

private theorem from_end (l : Half A B U s) (r : Half D E V t)
    (h : Cut A U C D V q) (f : q i = i) (m : s i ≠ i) :
    Starts A B C E D i (s i) ∨ Starts A B C E D (s i) i := by
  have z := l.marks i m
  have g : q (s i) = s i := (h.pair z.reverse).resolve_right fun e =>
    m (q.injective (e.trans f.symm))
  rcases z.1 with a|a
  · exact .inl ⟨a,l.turn rfl a,(complete h z a f g).imp_right (Or.imp_right r.retained)⟩
  exact .inr ⟨a,l.turn (l.involutive i) a,
    (complete h z.reverse a g f).imp_right (Or.imp_right r.retained)⟩

private theorem from_middle (l : Half A B U s) (r : Half D E V t)
    (h : Cut A U C D V q) (rev : Cut D V C A U q) (m : q i ≠ i) :
    Triple (edges A B C E D) i (q i) := by
  rcases center h m with g|g
  · exact .inr (middle ((flank h g rfl).imp_right l.retained) g
      ((flank rev g rfl).imp_right r.retained))
  have e := center_involutive h i
  exact .inl (middle ((flank h g e).imp_right l.retained) g
    ((flank rev g e).imp_right r.retained))

-- A transposition in q is either fixed pointwise or exchanged by s.
private theorem pair (hs : Function.Involutive s) (hq : Function.Involutive q)
    (ok : ∀ a, s a ≠ a → q a = a ∨ q a = s a) (m : q i ≠ i) :
    (s i = i ∧ s (q i) = q i) ∨ (s i = q i ∧ s (q i) = i) := by
  by_cases a : s i = i
  · refine .inl ⟨a,?_⟩
    by_contra n
    rcases ok _ n with u|u
    · exact m (q.injective u)
    exact m (s.injective (u.symm.trans ((hq i).trans a.symm)))
  have e := (ok i a).resolve_left m
  exact .inr ⟨e.symm,by rw [e,hs]⟩

private theorem restore (l : Half A B U s) (r : Half D E V t)
    (h : Cut A U C D V q) (rev : Cut D V C A U q)
    (out : p i = s (q (t i))) (move : p i ≠ i) :
    Triple (edges A B C E D) i (p i) := by
  have inv := center_involutive h
  by_cases f : q i = i
  · by_cases g : t i = i
    · rw [g,f] at out
      rw [out]
      exact (from_end l r h f (fun v => move (out.trans v))).imp early early
    have z := r.marks i g
    have u : q (t i) = t i := (rev.pair z.reverse).resolve_right fun e =>
      g (q.injective (e.trans f.symm))
    have st := pair l.involutive r.involutive (fun a n => by
      by_cases d : t a = a
      · exact .inl d
      exact .inr (h.overlap rev (l.marks a n) (r.marks a d)).symm) g
    rw [u] at out
    rcases st with ⟨_,v⟩|⟨_,v⟩
    · rw [out,v]
      exact (from_end r l rev f g).imp late late
    exact (move (out.trans v)).elim
  have sq := pair l.involutive inv (fun a n => h.pair (l.marks a n)) f
  have tq := (pair r.involutive inv (fun a n => rev.pair (r.marks a n)) f).imp
    And.left And.left
  have e : p i = q i := by
    rcases tq with a|a
    · rw [a] at out
      exact out.trans (sq.resolve_right (fun v => move (out.trans v.2))).2
    rw [a,inv] at out
    exact out.trans (sq.resolve_left (fun v => move (out.trans v.1))).1
  rw [e]
  exact from_middle l r h rev f

/-- Every nontrivial output pair has a three-gate alternating subsequence,
even when the implementation contains redundant gates. -/
theorem traces (A B C E D : Layer W) (p : Equiv.Perm W)
    (act : ∀ x, D.act (E.act (C.act (B.act (A.act x)))) = x ∘ p) :
    ∀ i, p i ≠ i → Triple (edges A B C E D) i (p i) := by
  have m : Meets A B C D E p := by
    intro x
    rw [← act x,Layer.inv,Layer.inv]
  obtain ⟨U,s,l⟩ := reduce A B
  obtain ⟨V,t,r⟩ := reduce D E
  let q := (t.trans p).trans s
  have e : Meets A U C D V q := by
    intro x
    have z := m (x ∘ s)
    rw [l.factor,r.factor,show (x ∘ s) ∘ s = x by
      funext i; exact congrArg x (l.involutive i)] at z
    exact z
  have h := e.cut l.reduced r.reduced
  have rev := e.reverse.cut r.reduced l.reduced
  have eq : q.symm = q := by
    apply Equiv.ext
    intro i
    exact q.injective ((q.apply_symm_apply i).trans (center_involutive h i).symm)
  rw [eq] at rev
  intro i move
  apply restore l r h rev _ move
  change p i = s (s (p (t (t i))))
  rw [l.involutive _,r.involutive i]

end Q1Grover.Borrowed.Swap
