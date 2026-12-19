import Q1Grover.BorrowedLayer

/-! A borrowed wire that carries a two-gate path into the cut must carry
the same path out again, unless the middle gates cancel. -/

namespace Q1Grover.Borrowed

variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j a : W} {s : State W}

noncomputable def run (L U V R : Layer W) (s : State W) :=
  R.act (V.act (U.act (L.act s)))

@[simp] theorem undo (L U V R : Layer W) (s : State W) :
    run R V U L (run L U V R s) = s := by simp [run]

theorem trim (L U V R : Layer W) :
    run L (U.diff V) (V.diff U) R = run L U V R := by
  funext s
  rw [run, run, Layer.cancel_common]

/-- Data output is independent of the borrowed input. -/
def Independent (D : W → Prop) (f : State W → State W) :=
  ∀ ⦃s t⦄, Agree D s t → Agree D (f s) (f t)

def Restores (D : W → Prop) (f : State W → State W) :=
  ∀ s a, ¬ D a → f s a = s a

/-- The two consequences of the contract used by the structural proof. -/
structure Protected (D : W → Prop) (f : State W → State W) : Prop where
  restores : Restores D f
  fixes : ∀ a, ¬D a → f (pulse a) = pulse a

theorem protect (h : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    Protected D (run L U V R) := by
  refine ⟨h, ?_⟩
  intro a ha
  funext j
  by_cases hj : D j
  · have same : Agree D (pulse a) (fun _ => false) :=
      fun k hk => pulse_ne (fun e => ha (e ▸ hk))
    rw [g same j hj, same j hj]
    simp [run]
  exact h _ _ hj

theorem Protected.rev (h : Protected D (run L U V R)) :
    Protected D (run R V U L) := by
  constructor
  · intro s a ha
    simpa using (h.restores (run R V U L s) a ha).symm
  · intro a ha
    simpa using (congrArg (run R V U L) (h.fixes a ha)).symm

def Reduced (U V : Layer W) : Prop := ∀ ⦃a j⦄, U.gate a j → V.gate a j → False

theorem Reduced.symm (h : Reduced U V) : Reduced V U := fun _ _ g k => h k g

theorem diff_reduced (U V : Layer W) : Reduced (U.diff V) (V.diff U) :=
  fun _ _ g h => g.2 h.1

open Layer

/-- Sending `i` through `a` into `j` forces the other half of the relay
and fixes how the data wires may participate in the middle layers. -/
def Shape (D : W → Prop) (L U V R : Layer W) : Prop :=
  ∀ ⦃i a j⦄, ¬ D a → L.gate i a → U.gate a j →
    V.gate i a ∧ R.gate a j ∧ ¬U.Target i ∧ ¬V.Source j

private theorem one_pulse (g : L.gate i a)
    (hp : Protected D (run L U V R)) (ha : ¬D a) :
    V.act (U.act (pulse a)) = R.act (pulse a) := by
  have e := congrArg R.act (hp.fixes a ha)
  rw [run, inv, pulse_fixed (not_source g)] at e
  exact e

private theorem pulse_to_target (h : U.gate a j) (hr : Reduced U V) :
    V.act (U.act (pulse a)) j = true := by
  have hj := (pulse_other (ne h)).mpr h
  by_cases ht : V.Target j
  · obtain ⟨k,t⟩ := ht
    have hak : a ≠ k := by
      rintro rfl
      exact hr h t
    have hz : U.act (pulse a) k = false := Bool.eq_false_iff.mpr (by
      intro hk
      exact ne t (U.out_eq ((pulse_other hak).mp hk) h))
    rw [hit t, hj, hz]
    rfl
  rw [keep ht, hj]

private theorem control_zero (h : V.act s = s) (g : V.gate j i) : s j = false := by
  have e := congrFun h i
  rw [hit g] at e
  cases h₁ : s i <;> cases h₂ : s j <;> simp_all

private theorem same_pulse (g : U.gate a j) (h : R.gate a j) :
    U.act (pulse a) = R.act (pulse a) := by
  funext k
  by_cases e : a = k
  · subst k; rw [pulse_own, pulse_own]
  apply Bool.eq_iff_iff.mpr
  rw [pulse_other e, pulse_other e]
  exact ⟨fun u => (U.out_eq g u) ▸ h, fun u => (R.out_eq h u) ▸ g⟩

/-- Immediately after L every coordinate varies freely. A layer can only
leave a coordinate alone or replace it by the XOR of two distinct ones. -/
private theorem unchanged {k : W} (e : ∀ s, U.act s k = s i) :
    k = i ∧ ¬U.Target i := by
  have eq : i = k := by
    apply Classical.byContradiction
    intro hn
    have bad := e (pulse k)
    rw [pulse_own, pulse_ne (Ne.symm hn)] at bad
    contradiction
  subst k
  refine ⟨rfl, ?_⟩
  rintro ⟨c,g⟩
  have bad := e (pulse c)
  rw [hit g, pulse_ne (ne g), pulse_self] at bad
  contradiction

private theorem clearing (hp : Protected D (run L U V R)) (ha : ¬D a)
    (f : L.gate i a) (g : U.gate a j) (h : R.gate a j) :
    V.gate i a ∧ ¬U.Target i := by
  have eq (s : State W) : V.act (U.act s) a = (s a ^^ s i) := by
    have e := hp.restores (L.act s) a ha
    rw [run, inv, ctrl h, hit f] at e
    exact e
  by_cases ht : V.Target a
  · obtain ⟨k,t⟩ := ht
    have e (s : State W) : U.act s k = s i := by
      have p := eq s
      rw [hit t, ctrl g] at p
      simpa using congrArg (fun b => s a ^^ b) p
    obtain ⟨rfl,keep_i⟩ := unchanged e
    exact ⟨t, keep_i⟩
  have bad := eq (pulse i)
  rw [keep ht, ctrl g, pulse_self, pulse_ne (ne f)] at bad
  contradiction

/-- The core four-layer rigidity lemma; no bound on the number of wires. -/
theorem Protected.shape (hp : Protected D (run L U V R)) (hr : Reduced U V) :
    Shape D L U V R := by
  intro i a j ha f g
  have cut := one_pulse f hp ha
  have h : R.gate a j := (pulse_other (ne g)).mp (by
    rw [← cut]
    exact pulse_to_target g hr)
  obtain ⟨t, stay⟩ := clearing hp ha f g h
  refine ⟨t,h,stay,?_⟩
  rintro ⟨k,v⟩
  have bad := control_zero (cut.trans (same_pulse g h).symm) v
  rw [(pulse_other (ne g)).mpr g] at bad
  contradiction

end Q1Grover.Borrowed
