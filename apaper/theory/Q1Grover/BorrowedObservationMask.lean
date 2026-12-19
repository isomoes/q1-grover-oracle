import Q1Grover.BorrowedCut

/-! Mask semantics for an arbitrary matching and its induced five-wire list. -/

namespace Q1Grover.Borrowed.Cut

open BorrowedExample (induced as_list as_relation cover layer_count layers
  column column_step step stepBit Matching dataWires)

variable {W : Type} {e : Index → W} {L : Layer W} {l : Gates} {i j : W}

abbrev Mask (W : Type) := W → Nat

def bits (x : Mask W) (k : Nat) : State W := fun w => (x w).testBit k

def Supported (e : Index → W) (x : Mask W) := ∀ w, ¬dataWires e w → x w = 0

open Classical in
noncomputable def push (L : Layer W) (x : Mask W) : Mask W := fun w =>
  if h : L.Target w then x w ^^^ x (Classical.choose h) else x w

theorem push_hit (g : L.gate i j) (x : Mask W) : push L x j = x j ^^^ x i := by
  have hj : L.Target j := ⟨i,g⟩
  rw [push, dif_pos hj, L.in_eq (Classical.choose_spec hj) g]

theorem push_keep (h : ¬L.Target j) (x : Mask W) : push L x j = x j := by
  rw [push, dif_neg h]

theorem bits_push (L : Layer W) (x : Mask W) (k : Nat) :
    bits (push L x) k = L.act (bits x k) := by
  funext j
  by_cases ht : L.Target j
  · obtain ⟨_,g⟩ := ht
    simp only [bits, push_hit g, Layer.hit g, Nat.testBit_xor]
  simp only [bits, push_keep ht, Layer.keep ht]

theorem mask_ext {x y : Mask W} (h : ∀ k, bits x k = bits y k) : x = y :=
  funext fun w => Nat.eq_of_testBit_eq fun k => congrFun (h k) w

theorem Supported.clean {x : Mask W} (hx : Supported e x) (k : Nat) :
    Clean (dataWires e) (bits x k) := by
  intro i hi
  simp [bits, hx i hi]

/-- The enumeration preserves the actual directed relation, since the
off-diagonal pulse responses recover each gate. -/
theorem inside_exists (inj : Function.Injective e) (L : Layer W) :
    ∃ l ∈ layers, Inside e L l := by
  obtain ⟨a,ma,fa⟩ := as_list (induced inj L)
  obtain ⟨b,mb,fb⟩ := cover a ma
  obtain ⟨B,gb,ab⟩ := as_relation b (layer_count.2.2 b mb)
  have same (s : State Index) : (induced inj L).act s = B.act s := by
    let x : Mask Index := fun i => if s i then 1 else 0
    have hx : column x 0 = s := by
      funext i
      cases h : s i <;> simp [column,x,h]
    have eq := congrArg (fun y => column y 0) (fb x)
    simpa only [column_step,hx,fa,ab] using eq
  refine ⟨b,mb,?_⟩
  intro i j
  rw [← gb]
  change (induced inj L).gate i j ↔ B.gate i j
  by_cases h : i = j
  · subst j
    exact ⟨fun g => (Layer.ne g rfl).elim, fun g => (Layer.ne g rfl).elim⟩
  rw [← Layer.pulse_other h, ← Layer.pulse_other h, same]

theorem Inside.dual (h : Inside e L l) : Inside e L.dual (l.map Prod.swap) := by
  intro i j
  change L.gate (e j) (e i) ↔ _
  rw [h, List.mem_map]
  constructor
  · exact fun g => ⟨(j,i),g,rfl⟩
  rintro ⟨⟨a,b⟩,g,eq⟩
  cases eq
  exact g

theorem matching_swap : ∀ l ∈ layers, Matching (l.map Prod.swap) := by decide +kernel

theorem Inside.step_eq (h : Inside e L l) (inj : Function.Injective e)
    (m : Matching l) (x : Mask Index) : step x l = push (induced inj L) x := by
  obtain ⟨B,gb,ab⟩ := as_relation l m
  have eq : B.gate = (induced inj L).gate := funext fun i => funext fun j =>
    propext ((gb i j).trans (h i j).symm)
  have rel : B = induced inj L := by
    generalize induced inj L = A at *
    cases B; cases A; simp_all
  subst B
  apply mask_ext
  intro k
  rw [bits_push, ab]
  exact column_step x k l

theorem push_inside (inj : Function.Injective e) (L : Layer W) {x : Mask W}
    (hx : Supported e x) : push L x ∘ e = push (induced inj L) (x ∘ e) := by
  apply mask_ext
  intro k
  change bits (push L x) k ∘ e = _
  rw [bits_push, bits_push]
  refine Eq.trans ?_ (BorrowedExample.induced_act inj L (bits x k))
  exact funext fun i => L.restrict_agree (hx.clean k) _ ⟨i,rfl⟩

end Q1Grover.Borrowed.Cut
