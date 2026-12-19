import Q1Grover.BorrowedNineModel
import Q1Grover.BorrowedCopies
import Q1Grover.BorrowedAllocation

/-! Consequences of the local nine-wire rigidity statement, allowing
arbitrary connections between copies and arbitrary workspace gates. -/
namespace Q1Grover.Borrowed.Nine.Copies

open Q1Grover.Borrowed.Copies (DisjointCopies)
open Probe (inside)

def Rigidity : Prop := ∀ {W : Type} {e : I → W} {L U V R : Layer W},
  Function.Injective e → (∀ s, run L U V R s ∘ e = target (s ∘ e)) →
  (∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t)) → Required e L U V R

abbrev Wires (k b : Nat) := (Fin k × I) ⊕ Fin b
variable {k b : Nat} {L U V R : Layer (Wires k b)}

def block (i : Fin k) (j : I) : Wires k b := .inl (i,j)

def goal (s : State (Wires k b)) : State (Wires k b)
  | .inl (i,j) => target (s ∘ block i) j
  | .inr a => s (.inr a)

theorem data_copies : DisjointCopies (block (k := k) (b := b)) :=
  fun _ _ _ _ h => Prod.mk.inj (Sum.inl.inj h)

theorem forced (rig : Rigidity) (h : ∀ s, run L U V R s = goal s) (i : Fin k) :
    Required (block i) L U V R := by
  apply rig (fun _ _ t => (data_copies t).2)
  · intro s
    rw [h]
    rfl
  intro s hs
  rw [h]
  rintro (⟨t,j⟩|a) outside
  · have ne : i ≠ t := by
      rintro rfl
      exact outside ⟨j,rfl⟩
    have zero : s ∘ block t = fun _ => false := by
      funext r
      apply hs
      rintro ⟨l,eq⟩
      exact ne (data_copies eq).1
    rw [goal,zero]
    fin_cases j <;> rfl
  exact hs _ outside

/-- There is no receiving port for a foreign x on any block: every
x and previous y sends, and every p already receives from a previous y. -/
theorem sends (rig : Rigidity) (h : ∀ s, run L U V R s = goal s) (i : Fin k) (j : J) :
    ∃ a : Fin b, L.gate (block i (x j)) (.inr a) := by
  obtain ⟨w,_,g,_⟩ := (forced rig h i).forward j
  rcases w with ⟨t,m⟩|a
  · have cover : ∀ z : I, ∃ d : J, z = x d ∨ z = prevY d ∨ z = p d := by decide
    have d := forced rig h t
    obtain ⟨r,rfl|rfl|rfl⟩ := cover m
    · obtain ⟨_,_,f,_⟩ := d.forward r
      exact (L.separate g f).elim
    · exact (L.separate g (d.left r)).elim
    · have ne : ∀ u v : J, x u ≠ prevY v := by decide
      exact (ne j r (data_copies (L.in_eq g (d.left r))).2).elim
  exact ⟨a,g⟩

theorem lower (rig : Rigidity) (h : ∀ s, run L U V R s = goal s) : 3 * k ≤ b := by
  let a := fun t : Fin k × J => (sends rig h t.1 t.2).choose
  have hit (t : Fin k × J) : L.gate (block t.1 (x t.2)) (.inr (a t)) :=
    (sends rig h t.1 t.2).choose_spec
  have inj : Function.Injective a := by
    intro t u eq
    have g := hit t
    rw [eq] at g
    obtain ⟨i,j⟩ := data_copies (L.in_eq g (hit u))
    exact Prod.ext i (Fin.ext (congrArg (@Fin.val 9) j))
  simpa [J,Nat.mul_comm] using Fintype.card_le_of_injective a inj

theorem no_three (rig : Rigidity) (pos : 0 < k) (U V R : Layer (Wires k b)) :
    ¬∀ s, run .empty U V R s = goal s :=
  fun h => (forced rig h ⟨0,pos⟩).left 0

open Classical in
theorem occupied (P : Wires k b → Prop) (f g : J → I)
    (inj : ∀ a c : J ⊕ J, Sum.elim f g a = Sum.elim f g c → a = c)
    (hf : ∀ i j, P (block i (f j))) (hg : ∀ i j, P (block i (g j))) :
    6 * k ≤ (Finset.univ.filter P).card := by
  let wire := fun z : Fin k × (J ⊕ J) => block (b := b) z.1 (Sum.elim f g z.2)
  have one : Function.Injective wire := by
    intro t u e
    obtain ⟨i,j⟩ := data_copies e
    exact Prod.ext i (inj _ _ j)
  have sub : Finset.univ.image wire ⊆ Finset.univ.filter P := by
    intro w hw
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases j with
    | inl j => exact hf i j
    | inr j => exact hg i j
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (fun _ _ _ _ e => one e)] at le
  simpa [J,Fintype.card_sum,Nat.mul_comm] using le

/-- Count only data controls in L,V and data targets in U,R. In particular
the two sets of outside wires need not have been identified with each other. -/
theorem layer_lower (rig : Rigidity) (h : ∀ s, run L U V R s = goal s) :
    6*k ≤ L.cost ∧ 6*k ≤ U.cost ∧ 6*k ≤ V.cost ∧ 6*k ≤ R.cost := by
  have d := forced rig h
  rw [← L.source_card,← U.target_card,← V.source_card,← R.target_card]
  refine ⟨occupied _ prevY x (by decide) (fun i j => ⟨_,(d i).left j⟩) ?_,
    occupied _ p y (by decide) (fun i j => ⟨_,(d i).front j⟩) ?_,
    occupied _ p x (by decide) (fun i j => ⟨_,(d i).back j⟩) ?_,
    occupied _ x y (by decide) (fun i j => ⟨_,(d i).right j⟩) ?_⟩
  · intro i j
    obtain ⟨_,_,g,_⟩ := (d i).forward j
    exact ⟨_,g⟩
  · intro i j
    obtain ⟨_,_,_,g⟩ := (d i).forward j
    exact ⟨_,g⟩
  · intro i j
    obtain ⟨_,_,g,_⟩ := (d i).reverse j
    exact ⟨_,g⟩
  · intro i j
    obtain ⟨_,_,_,g⟩ := (d i).reverse j
    exact ⟨_,g⟩

theorem cost_lower (rig : Rigidity) (h : ∀ s, run L U V R s = goal s) :
    24*k ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨_,_,_,_⟩ := layer_lower rig h
  omega

end Q1Grover.Borrowed.Nine.Copies
