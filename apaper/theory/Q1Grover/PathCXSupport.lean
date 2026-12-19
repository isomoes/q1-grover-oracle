import Q1Grover.PathCX

/-! Coefficient semantics for a phase-free permutation, §1 of `../path-cx.md`.
An input coefficient can itself be a vector indexed by an external reference.
The common normalization factor for the plus wires is absorbed in the input. -/

namespace Q1Grover.PathCX.Layout

variable (l : Layout) {A : Type} [Zero A]

/-- Canonical label for a data and borrowed-wire assignment on the support. -/
def visible (s : State) : State := fun i =>
  if 0 < i ∧ i < l.d ∧ l.kind i = .plus then false else s i

/-- End-to-end CNOT, which is its own inverse. -/
def ideal (s : State) : State := fun i =>
  if i = l.d then s 0 ^^ s i else s i

open Classical in
/-- Zeros constrain support; plus wires replicate a single coefficient. -/
noncomputable def input (ψ : State → A) (s : State) : A :=
  if l.Legal s then ψ (l.visible s) else 0

/-- Output coefficients are input coefficients at the inverse image. -/
def Coherent (w : List ℕ) (A : Type) [Zero A] : Prop :=
  ∀ (ψ : State → A) (t : State), l.input ψ (run w.reverse t) = l.input ψ (l.ideal t)

private theorem ideal_legal (s : State) : l.Legal (l.ideal s) ↔ l.Legal s := by
  constructor <;> intro hs <;> constructor
  · intro i hi
    simpa [ideal, Nat.ne_of_gt hi] using hs.1 i hi
  · intro i hi hd hz
    simpa [ideal, Nat.ne_of_lt hd] using hs.2 i hi hd hz
  · intro i hi
    simp [ideal, Nat.ne_of_gt hi, hs.1 i hi]
  · intro i hi hd hz
    simp [ideal, Nat.ne_of_lt hd, hs.2 i hi hd hz]

private theorem visible_ideal (s t : State) (h0 : t 0 = s 0) :
    l.visible s = l.visible (l.ideal t) →
    t l.d = (s 0 ^^ s l.d) ∧
    ∀ i, 0 < i → i < l.d → l.kind i ≠ .plus → t i = s i := by
  intro he
  constructor
  · have h : s l.d = (s 0 ^^ t l.d) := by
      simpa [visible, ideal, h0] using congrFun he l.d
    rw [h]
    simp
  · intro i hi hd hp
    simpa [visible, ideal, hp, Nat.ne_of_lt hd] using (congrFun he i).symm

variable {l} {w : List ℕ}

theorem Correct.coherent (h : l.Correct w) : l.Coherent w A := by
  intro ψ t
  have back : run w (run w.reverse t) = t := by simpa using undo w.reverse t
  by_cases hs : l.Legal (run w.reverse t)
  · have ht := h.legal hs
    rw [back] at ht
    rw [input, input, if_pos hs, if_pos ((l.ideal_legal t).mpr ht)]
    apply congrArg ψ
    funext i
    by_cases e : i = l.d
    · have target := h.target _ hs
      rw [back, control] at target
      simp [visible, ideal, e, target]
    · by_cases pos : i = 0
      · simp [visible, ideal, pos, Nat.ne_of_lt l.pos]
      by_cases hd : i < l.d
      · by_cases hp : l.kind i = .plus
        · simp [visible, hp, hd, Nat.pos_of_ne_zero pos]
        have keep := h.restore _ hs i (Nat.pos_of_ne_zero pos) hd hp
        rw [back] at keep
        simp [visible, ideal, e, keep]
      · have ho : l.d < i := by omega
        simp [visible, ideal, e, ht.1 i ho, hs.1 i ho]
  · have ht : ¬l.Legal (l.ideal t) := fun hl =>
      hs (h.reverse_legal ((l.ideal_legal t).mp hl))
    rw [input, input, if_neg hs, if_neg ht]

/-- Exact equality on the specified superpositions is equivalent to the
label test used in the lower bound, for any nontrivial coefficient space. -/
theorem correct_iff_coherent (l : Layout) (w : List ℕ) (nz : ∃ x : A, x ≠ 0) :
    l.Correct w ↔ (∀ i ∈ w, i < l.d) ∧ l.Coherent w A := by
  classical
  refine ⟨fun h => ⟨h.bounded, h.coherent⟩, ?_⟩
  rintro ⟨bounded, same⟩
  obtain ⟨x, hx⟩ := nz
  have recover (s : State) (hs : l.Legal s) :
      l.visible s = l.visible (l.ideal (run w s)) := by
    have eq := same (fun u => if l.visible s = u then x else 0) (run w s)
    rw [undo, input, input, if_pos hs, if_pos rfl] at eq
    by_contra ne
    simp [ne, hx] at eq
  have contract (s : State) (hs : l.Legal s) :=
    l.visible_ideal s (run w s) (control w s) (recover s hs)
  exact ⟨bounded, fun s hs => (contract s hs).1, fun s hs => (contract s hs).2⟩

end Q1Grover.PathCX.Layout
