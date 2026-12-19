import Std

/-! Parallel CNOTs on a fixed set of wires. The matching is directed; the
source and target sets are disjoint. A layer is allowed to be empty. -/

namespace Q1Grover.Borrowed

abbrev State (W : Type) := W → Bool

structure Layer (W : Type) where
  gate : W → W → Prop
  out_eq : ∀ {i j k}, gate i j → gate i k → j = k
  in_eq : ∀ {i j k}, gate i k → gate j k → i = j
  separate : ∀ {i j k}, gate i j → gate j k → False

variable {W : Type} {i j k a : W} {s t : State W}

def Agree (D : W → Prop) (s t : State W) := ∀ i, D i → s i = t i
def Clean (D : W → Prop) (s : State W) := ∀ i, ¬D i → s i = false

open Classical in
noncomputable def pulse (a : W) : State W := fun i => decide (i = a)

@[simp] theorem pulse_self (a : W) : pulse a a = true := by simp [pulse]

theorem pulse_ne (h : i ≠ j) : pulse i j = false := by simp [pulse, Ne.symm h]

namespace Layer

variable {L M N : Layer W} {D : W → Prop}

def Source (L : Layer W) (i : W) : Prop := ∃ j, L.gate i j
def Target (L : Layer W) (j : W) : Prop := ∃ i, L.gate i j
def Idle (L : Layer W) (i : W) : Prop := ¬ L.Source i ∧ ¬ L.Target i
def Only (D : W → Prop) (L : Layer W) : Prop :=
  ∀ ⦃i j⦄, L.gate i j → D i ∧ D j

theorem ne (h : L.gate i j) : i ≠ j := by
  rintro rfl
  exact L.separate h h

theorem not_target (h : L.gate i j) : ¬L.Target i :=
  fun ⟨_, g⟩ => L.separate g h

theorem not_source (h : L.gate i j) : ¬L.Source j :=
  fun ⟨_, g⟩ => L.separate h g

open Classical in
noncomputable def act (L : Layer W) (s : State W) : State W := fun j =>
  if h : L.Target j then s j ^^ s (Classical.choose h) else s j

theorem hit (h : L.gate i j) (s : State W) : L.act s j = (s j ^^ s i) := by
  have hj : L.Target j := ⟨i, h⟩
  rw [act, dif_pos hj, L.in_eq (Classical.choose_spec hj) h]

theorem keep (h : ¬ L.Target j) (s : State W) : L.act s j = s j := by
  rw [act, dif_neg h]

theorem ctrl (h : L.gate i j) (s : State W) : L.act s i = s i :=
  keep (not_target h) s

@[simp] theorem inv (L : Layer W) (s : State W) : L.act (L.act s) = s := by
  funext j
  by_cases hj : L.Target j
  · obtain ⟨i,h⟩ := hj
    rw [hit h, hit h, ctrl h]
    simp
  · rw [keep hj, keep hj]

@[simp] theorem zero (L : Layer W) : L.act (fun _ => false) = fun _ => false := by
  funext j
  by_cases hj : L.Target j
  · obtain ⟨i,h⟩ := hj
    rw [hit h]
    rfl
  exact keep hj _

theorem pulse_own (L : Layer W) (a : W) : L.act (pulse a) a = true := by
  by_cases ha : L.Target a
  · obtain ⟨_, h⟩ := ha
    rw [hit h, pulse_self, pulse_ne (ne h).symm]
    rfl
  rw [keep ha, pulse_self]

theorem pulse_other (h : a ≠ j) :
    L.act (pulse a) j = true ↔ L.gate a j := by
  by_cases hj : L.Target j
  · obtain ⟨i,g⟩ := hj
    rw [hit g, pulse_ne h]
    by_cases e : a = i
    · subst i; simp [g]
    · simp [pulse_ne e, show ¬L.gate a j from fun k => e (L.in_eq k g)]
  rw [keep hj, pulse_ne h]
  simp [show ¬L.gate a j from fun k => hj ⟨_, k⟩]

theorem pulse_fixed (h : ¬L.Source a) : L.act (pulse a) = pulse a := by
  funext j
  by_cases e : a = j
  · subst j; rw [pulse_own, pulse_self]
  rw [pulse_ne e]
  have hne : L.act (pulse a) j ≠ true := fun k => h ⟨j, (pulse_other e).mp k⟩
  exact Bool.eq_false_iff.mpr hne

def empty : Layer W :=
  ⟨fun _ _ => False, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩

@[simp] theorem empty_act (s : State W) : (empty : Layer W).act s = s := by
  funext j
  exact keep (fun ⟨_, h⟩ => False.elim h) s

def filter (L : Layer W) (P : W → W → Prop) : Layer W where
  gate i j := L.gate i j ∧ P i j
  out_eq h g := L.out_eq h.1 g.1
  in_eq h g := L.in_eq h.1 g.1
  separate h g := L.separate h.1 g.1

def restrict (D : W → Prop) (L : Layer W) := L.filter fun i j => D i ∧ D j

theorem restrict_only (D : W → Prop) (L : Layer W) : Only D (L.restrict D) :=
  fun _ _ h => h.2

theorem Only.agree (h : Only D L) (hs : Agree D s t) :
    Agree D (L.act s) (L.act t) := by
  intro j hj
  by_cases ht : L.Target j
  · obtain ⟨_, g⟩ := ht
    rw [hit g, hit g, hs _ hj, hs _ (h g).1]
  rw [keep ht, keep ht, hs _ hj]

theorem Only.outside (h : Only D L) (ha : ¬D a) (s : State W) : L.act s a = s a :=
  keep (fun ⟨_, g⟩ => ha (h g).2) s

theorem restrict_agree (L : Layer W) (hs : Clean D s) :
    Agree D (L.act s) ((L.restrict D).act s) := by
  intro j hj
  by_cases ht : L.Target j
  · obtain ⟨i,g⟩ := ht
    rw [hit g]
    by_cases hi : D i
    · exact (hit (L := L.restrict D) ⟨g, hi, hj⟩ s).symm
    have no : ¬(L.restrict D).Target j := by
      rintro ⟨k, h⟩
      exact hi ((L.in_eq h.1 g) ▸ h.2.1)
    simp [keep no, hs i hi]
  rw [keep ht, keep (L := L.restrict D) (fun ⟨_, g⟩ => ht ⟨_, g.1⟩)]

/-- Removing the common gates of consecutive layers leaves their product unchanged. -/
def diff (L M : Layer W) := L.filter fun i j => ¬M.gate i j

private theorem diff_free (h : ¬∃ i, L.gate i j ∧ M.gate i j)
    (s : State W) : (L.diff M).act s j = L.act s j := by
  by_cases ht : L.Target j
  · obtain ⟨i,g⟩ := ht
    rw [hit g, hit (L := L.diff M) (i := i) ⟨g, fun k => h ⟨i,g,k⟩⟩]
  rw [keep ht, keep (L := L.diff M) (fun ⟨_,g⟩ => ht ⟨_,g.1⟩)]

theorem cancel_common (L M : Layer W) (s : State W) :
    (M.diff L).act ((L.diff M).act s) = M.act (L.act s) := by
  funext j
  by_cases hc : ∃ i, L.gate i j ∧ M.gate i j
  · obtain ⟨i,g,h⟩ := hc
    have no₁ : ¬(M.diff L).Target j := by
      rintro ⟨k,u⟩
      exact u.2 ((M.in_eq h u.1) ▸ g)
    have no₂ : ¬(L.diff M).Target j := by
      rintro ⟨k,u⟩
      exact u.2 ((L.in_eq g u.1) ▸ h)
    rw [keep no₁, keep no₂, hit h, hit g, ctrl g]
    simp
  rw [diff_free (L := M) (M := L) (j := j) (fun ⟨i,h,g⟩ => hc ⟨i,g,h⟩)]
  by_cases ht : M.Target j
  · obtain ⟨i,h⟩ := ht
    have hi : ¬∃ k, L.gate k i ∧ M.gate k i :=
      fun ⟨_, _, g⟩ => M.separate g h
    rw [hit h, hit h, diff_free hc, diff_free hi]
  rw [keep ht, keep ht, diff_free hc]

end Layer

end Q1Grover.Borrowed
