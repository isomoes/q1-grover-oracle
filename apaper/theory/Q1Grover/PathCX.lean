import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

/-! Directed-path CNOTs on fixed labels. See `../path-cx.md` for the reduction
from coherent correctness to a condition on the computational support.

Wire numbers are naturals. A layout fixes the last wire `d`; unused coordinates
are padded with zeros. A gate is the index of its control, its target is the
next wire, and the gate list is in chronological order. -/

namespace Q1Grover.PathCX

inductive Relay where
  | zero | plus | borrowed
  deriving DecidableEq, Repr

structure Layout where
  d : ℕ
  pos : 0 < d
  kind : ℕ → Relay  -- used only at indices strictly between 0 and d

abbrev State := ℕ → Bool

def gate (i : ℕ) (s : State) : State :=
  fun k => if k = i + 1 then s i ^^ s k else s k

def run (w : List ℕ) (s : State) : State := w.foldl (fun t i => gate i t) s

@[simp] theorem run_nil (s : State) : run [] s = s := rfl

@[simp] theorem run_cons (g : ℕ) (w : List ℕ) (s : State) :
    run (g :: w) s = run w (gate g s) := rfl

theorem run_append (u v : List ℕ) (s : State) :
    run (u ++ v) s = run v (run u s) := List.foldl_append

@[simp] theorem undo (w : List ℕ) (s : State) : run w.reverse (run w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, run_cons, run_append, ih, run_cons, run_nil]
    funext k
    by_cases h : k = i + 1 <;> simp [gate, h]

theorem agree {s t : State} {j : ℕ} (w : List ℕ)
    (h : ∀ k ≤ j, s k = t k) : ∀ k ≤ j, run w s k = run w t k := by
  induction w generalizing s t with
  | nil => exact h
  | cons i w ih =>
    apply ih
    intro k hk
    simp only [gate]
    split
    · rw [h k hk, h i (by omega)]
    · exact h k hk

@[simp] theorem control (w : List ℕ) (s : State) : run w s 0 = s 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => simp [ih, gate]

namespace Layout

variable (l : Layout)

/-- Computational labels with the prescribed zeros. Plus labels are free. -/
def Legal (s : State) : Prop :=
  (∀ i, l.d < i → s i = false) ∧
  (∀ i, 0 < i → i < l.d → l.kind i = .zero → s i = false)

abbrev Inputs := {s : State // l.Legal s}

instance : Finite l.Inputs := by
  apply Finite.of_injective (fun s : l.Inputs => fun i : Fin (l.d + 1) => s.val i)
  intro s t h
  apply Subtype.ext
  funext i
  by_cases hi : l.d < i
  · rw [s.property.1 i hi, t.property.1 i hi]
  · exact congrFun h ⟨i, by omega⟩

/-- A freely varying source other than the control. -/
def a (i : ℕ) : Bool := decide (0 < i ∧ l.kind i ≠ .zero)

/-- A destination whose label must be restored. -/
def b (i : ℕ) : Bool := decide (i + 1 < l.d ∧ l.kind (i + 1) ≠ .plus)

def left (i : ℕ) : ℕ := if l.a i then 4 else 2
def right (i : ℕ) : ℕ := if l.b i then 4 else 2

structure Correct (w : List ℕ) : Prop where
  bounded : ∀ i ∈ w, i < l.d
  target : ∀ s, l.Legal s → run w s l.d = (s 0 ^^ s l.d)
  restore : ∀ s, l.Legal s → ∀ i, 0 < i → i < l.d → l.kind i ≠ .plus → run w s i = s i

theorem outside {w : List ℕ} (hw : ∀ i ∈ w, i < l.d) {j : ℕ} (hj : l.d < j)
    (s : State) : run w s j = s j := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    rw [run_cons, ih (fun g h => hw g (by simp [h]))]
    simp [gate, show j ≠ i + 1 by omega]

variable {l} {w : List ℕ}

theorem Correct.legal (h : l.Correct w) {s : State} (hs : l.Legal s) :
    l.Legal (run w s) := by
  constructor
  · intro i hi
    rw [l.outside h.bounded hi, hs.1 i hi]
  · intro i hi hd hz
    rw [h.restore s hs i hi hd (by simp [hz]), hs.2 i hi hd hz]

/-- The reverse word starts from *all* legal labels, including all plus labels. -/
theorem Correct.reverse_legal (h : l.Correct w) {s : State} (hs : l.Legal s) :
    l.Legal (run w.reverse s) := by
  let f : l.Inputs → l.Inputs := fun t => ⟨run w t.val, h.legal t.property⟩
  have inj : Function.Injective f := by
    intro u v e
    have he : run w u.val = run w v.val := congrArg Subtype.val e
    apply Subtype.ext
    simpa using congrArg (run w.reverse) he
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj ⟨s, hs⟩
  have he : run w t.val = s := congrArg Subtype.val ht
  rw [← he, undo]
  exact t.property

end Layout

/-! Subsets of the signals crossing one cut. The elements are entire functions
on the input set, so the chosen subset cannot depend on the input. -/

private abbrev Signal (α : Type) := α → Bool

private def z {α : Type} : Signal α := fun _ => false
private def add {α : Type} (f g : Signal α) : Signal α := fun s => f s ^^ g s

variable {α : Type}

@[simp] private theorem add_z (f : Signal α) : add f z = f := by
  funext s; simp [add, z]

@[simp] private theorem z_add (f : Signal α) : add z f = f := by
  funext s; simp [add, z]

private theorem add_comm (f g : Signal α) : add f g = add g f := by
  funext s; exact Bool.xor_comm _ _

private theorem add_assoc (f g h : Signal α) : add (add f g) h = add f (add g h) := by
  funext s; exact Bool.xor_assoc _ _ _

private theorem cancel (f g : Signal α) : add f (add f g) = g := by
  funext s; simp [add]

private theorem eq_of_sum_zero {f g : Signal α} (h : add f g = z) : f = g := by
  rw [← add_z f, ← h, cancel]

private def total : List (Signal α) → Signal α
  | [] => z
  | v :: vs => add v (total vs)

private def Pick : List (Signal α) → Signal α → Prop
  | [], f => f = z
  | v :: vs, f => Pick vs f ∨ ∃ g, Pick vs g ∧ f = add v g

private theorem Pick.add_closed {vs : List (Signal α)} {f g : Signal α}
    (hf : Pick vs f) (hg : Pick vs g) : Pick vs (add f g) := by
  induction vs generalizing f g with
  | nil => simp [Pick] at hf hg ⊢; simp [hf, hg]
  | cons v vs ih =>
    rw [Pick] at hf hg ⊢
    rcases hf with hf | ⟨f', hf, rfl⟩ <;> rcases hg with hg | ⟨g', hg, rfl⟩
    · exact .inl (ih hf hg)
    · exact .inr ⟨_, ih hg hf, by rw [add_comm, add_assoc]⟩
    · exact .inr ⟨_, ih hf hg, add_assoc ..⟩
    · left
      rw [add_assoc, add_comm f', add_assoc, cancel]
      exact ih hg hf

private theorem Pick.one {a f : Signal α} (h : Pick [a] f) : f = z ∨ f = a := by
  simpa [Pick] using h

private theorem Pick.two {a b f : Signal α} (h : Pick [a,b] f) :
    f = z ∨ f = a ∨ f = b ∨ f = add a b := by
  rw [Pick] at h
  rcases h with h | ⟨g, hg, rfl⟩
  · rcases h.one with rfl | rfl <;> simp
  · rcases hg.one with rfl | rfl <;> simp

/-- With at most three messages of total zero, the chosen subset or its
complement contains at most one member. -/
private theorem Pick.short {vs : List (Signal α)} {f : Signal α}
    (h : Pick vs f) (nz : f ≠ z)
    (small : vs.length ≤ 1 ∨ (vs.length ≤ 3 ∧ total vs = z)) : f ∈ vs := by
  match vs with
  | [] => exact (nz h).elim
  | [a] => simp [h.one.resolve_left nz]
  | [a,b] =>
    have ht : add a b = z := by simpa [total] using small
    rcases h.two with e | e | e | e <;> simp_all
  | [a,b,c] =>
    have ht : add a (add b c) = z := by simpa [total] using small
    have ha := eq_of_sum_zero ht
    have hb : add a b = c := by rw [ha, add_comm, cancel]
    have hc : add a c = b := by rw [ha, add_comm b, add_comm, cancel]
    rw [Pick] at h
    rcases h with h | ⟨g, hg, rfl⟩
    · rcases h.two with e | e | e | e <;> simp_all
    · rcases hg.two with rfl | rfl | rfl | rfl <;> simp_all
  | _ :: _ :: _ :: _ :: _ => simp at small

namespace Layout

private def unit (i : ℕ) : State := fun k => decide (k = i)

private theorem unit_run (w : List ℕ) (i : ℕ) :
    ∀ k ≤ i, run w (unit i) k = unit i k := by
  induction w using List.reverseRecOn with
  | nil => intro k _; rfl
  | append_singleton w g ih =>
    intro k hk
    rw [run_append, run_cons, run_nil]
    by_cases he : k = g + 1
    · simp [gate, he, ih g (by omega), ih (g + 1) (by omega), unit, show g ≠ i by omega]
    · simp [gate, he, ih k hk]

variable (l : Layout)

private theorem unit_legal {i : ℕ} (hi : i < l.d) (ha : i = 0 ∨ l.a i = true) :
    l.Legal (unit i) := by
  constructor
  · intro k hk
    simp [unit, show k ≠ i by omega]
  · intro k hk _ hz
    have hne : k ≠ i := by
      rintro rfl
      simp [a, hz, Nat.ne_of_gt hk] at ha
    simp [unit, hne]

/-- The same cut in time has to work simultaneously on every legal label. -/
def Carries (w : List ℕ) (j : ℕ) : Prop :=
  ∀ s, l.Legal s → run w s j = s 0

private theorem carries_free {w : List ℕ} {j : ℕ} (hj : j < l.d) (h : l.Carries w j) :
    l.a j = false := by
  by_contra! e
  have ne : j ≠ 0 := by
    intro he
    simp [a, he] at e
  have test := h (unit j) (l.unit_legal hj (.inr (by simpa using e)))
  rw [unit_run w j j le_rfl] at test
  simp [unit, Ne.symm ne] at test

private def ctrl : Signal l.Inputs := fun s => s.val 0

private theorem ctrl_ne : l.ctrl ≠ z := by
  intro h
  have ht := congrFun h ⟨unit 0, l.unit_legal l.pos (.inl rfl)⟩
  simp [ctrl, z, unit] at ht

private def clip (j : ℕ) (s : State) : State := fun k => if k ≤ j then s k else false

private theorem clip_legal (j : ℕ) (s : l.Inputs) : l.Legal (clip j s.val) := by
  constructor
  · intro k hk
    simp [clip, s.property.1 k hk]
  · intro k hk hd hz
    simp [clip, s.property.2 k hk hd hz]

private def output (j : ℕ) (w : List ℕ) (k : ℕ) : Signal l.Inputs :=
  fun s => run w (clip j s.val) k

-- Prepending the most recent message makes the invariant a forward induction.
private def collect (j : ℕ) : List ℕ → List (Signal l.Inputs)
  | [] => []
  | i :: rest =>
    if i = j then (fun s => run rest.reverse s.val j) :: collect j rest
    else collect j rest

private def messages (j : ℕ) (w : List ℕ) := l.collect j w.reverse

private theorem messages_step (j : ℕ) (w : List ℕ) (i : ℕ) :
    l.messages j (w ++ [i]) =
      if i = j then (fun s => run w s.val j) :: l.messages j w else l.messages j w := by
  simp [messages, collect]

private theorem messages_length (j : ℕ) (w : List ℕ) :
    (l.messages j w).length = w.count j := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    by_cases hi : i = j <;> simp [messages_step, hi, ih]

private theorem message_prefix (j : ℕ) (w : List ℕ) (h : l.ctrl ∈ l.messages j w) :
    ∃ u v, w = u ++ v ∧ l.Carries u j := by
  induction w using List.reverseRecOn with
  | nil => simp [messages, collect] at h
  | append_singleton w i ih =>
    rw [messages_step] at h
    have old (h' : l.ctrl ∈ l.messages j w) : ∃ u v, w ++ [i] = u ++ v ∧ l.Carries u j := by
      obtain ⟨u, v, rfl, hc⟩ := ih h'
      exact ⟨u, v ++ [i], List.append_assoc .., hc⟩
    split at h
    · rcases List.mem_cons.mp h with e | past
      · exact ⟨w, [i], rfl, fun s hs => (congrFun e ⟨s, hs⟩).symm⟩
      · exact old past
    · exact old h

/-- Right-side rows are subset XORs of the messages when the right input
is zero. Only the first right row necessarily sees *every* message. -/
private theorem messages_spec (j : ℕ) (w : List ℕ) :
    (∀ k, j < k → Pick (l.messages j w) (l.output j w k)) ∧
      total (l.messages j w) = l.output j w (j + 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz (k : ℕ) (hk : j < k) : l.output j [] k = z := by
      funext s; simp [output, clip, z, Nat.not_le.mpr hk]
    exact ⟨fun k hk => hz k hk, (hz _ (by omega)).symm⟩
  | append_singleton w g ih =>
    have hg (k : ℕ) : l.output j (w ++ [g]) k =
        if k = g + 1 then add (l.output j w g) (l.output j w k) else l.output j w k := by
      funext s
      by_cases he : k = g + 1 <;> simp [output, run_append, gate, he, add]
    rw [messages_step]
    by_cases e : g = j
    · subst g
      rw [if_pos rfl]
      have same : (fun s : l.Inputs => run w s.val j) = l.output j w j := by
        funext s
        exact agree w (fun k hk => by simp [clip, hk]) j le_rfl
      rw [same]
      constructor
      · intro k hk
        rw [hg, Pick]
        split
        · exact .inr ⟨_, ih.1 k hk, rfl⟩
        · exact .inl (ih.1 k hk)
      · rw [total, ih.2, hg, if_pos rfl]
    · rw [if_neg e]
      constructor
      · intro k hk
        rw [hg]
        split
        · exact Pick.add_closed (ih.1 g (by omega)) (ih.1 k hk)
        · exact ih.1 k hk
      · rw [hg, if_neg (by omega), ih.2]

private theorem crosses {j : ℕ} {w : List ℕ} (hp : Pick (l.messages j w) l.ctrl) :
    0 < w.count j := by
  rw [← l.messages_length]
  generalize l.messages j w = vs at *
  cases vs with
  | nil => exact (l.ctrl_ne hp).elim
  | cons => simp

variable {l} {w : List ℕ}

/-- A prefix carrying the bare control to `j` must cross every earlier
edge, and cross at least twice when the source has its own free input. -/
private theorem Carries.half {j : ℕ} (h : l.Carries w j) (hj : j < l.d)
    (i : ℕ) (hi : i < j) : l.left i ≤ 2 * w.count i := by
  have hp := (l.messages_spec i w).1 j hi
  have hout : l.output i w j = l.ctrl := by
    funext s
    exact (h _ (l.clip_legal i s)).trans (by simp [clip, ctrl])
  rw [hout] at hp
  have pos := l.crosses hp
  unfold left
  by_cases small : w.count i ≤ 1
  · have mem := hp.short l.ctrl_ne (.inl (by rw [l.messages_length]; exact small))
    obtain ⟨u, _, _, hu⟩ := l.message_prefix i w mem
    rw [l.carries_free (by omega) hu]
    simp
    omega
  · split <;> omega

private theorem Correct.pick (h : l.Correct w) {j : ℕ} (hj : j < l.d) :
    Pick (l.messages j w) l.ctrl := by
  have hout : l.output j w l.d = l.ctrl := by
    funext s
    rw [output, h.target _ (l.clip_legal j s)]
    simp [clip, ctrl, Nat.not_le.mpr hj]
  rw [← hout]
  exact (l.messages_spec j w).1 _ hj

private theorem Correct.total_zero (h : l.Correct w) {j : ℕ} (hb : l.b j = true) :
    total (l.messages j w) = z := by
  simp only [b, decide_eq_true_eq] at hb
  rw [(l.messages_spec j w).2]
  funext s
  rw [output, h.restore _ (l.clip_legal j s) (j + 1) (by omega) hb.1 hb.2]
  simp [clip, z]

theorem Correct.crosses (h : l.Correct w) {j : ℕ} (hj : j < l.d) : 0 < w.count j :=
  l.crosses (h.pick hj)

/-- The key nonlocal implication (§4): a below-right-cost edge has a
pure-control occurrence. Both halves of the word pay for reaching that
occurrence, forcing the left cost on *every* earlier edge. -/
theorem Correct.low_right (h : l.Correct w) {j : ℕ} (hj : j < l.d)
    (low : w.count j < l.right j) :
    l.a j = false ∧ (w.count j = 1 → l.b j = false) ∧
    ∀ i < j, l.left i ≤ w.count i := by
  have mem : l.ctrl ∈ l.messages j w := by
    apply (h.pick hj).short l.ctrl_ne
    rw [l.messages_length]
    unfold right at low
    split at low
    · next hb => exact .inr ⟨by omega, h.total_zero hb⟩
    · exact .inl (by omega)
  have once (he : w.count j = 1) : l.b j = false := by
    by_cases hb : l.b j = true
    · have ht := h.total_zero hb
      rw [← l.messages_length] at he
      obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp he
      rw [hf] at ht mem
      simp only [List.mem_singleton] at mem
      exact (l.ctrl_ne (by simpa [total, ← mem] using ht)).elim
    · simpa using hb
  obtain ⟨u, v, rfl, hu⟩ := l.message_prefix j w mem
  refine ⟨l.carries_free hj hu, once, ?_⟩
  have hv : l.Carries v.reverse j := by
    intro s hs
    have hr := h.reverse_legal hs
    rw [List.reverse_append, run_append] at hr
    have here := hu _ hr
    rw [control, control] at here
    rw [← show run u (run u.reverse (run v.reverse s)) = run v.reverse s from
      by simpa using undo u.reverse (run v.reverse s)]
    exact here
  intro i hi
  have first := hu.half hj i hi
  have last := hv.half hj i hi
  rw [List.count_reverse] at last
  rw [List.count_append]
  omega

inductive Center where
  | vertex (k : ℕ)
  | edge (j : ℕ)
  deriving Repr, DecidableEq

variable (l)

def Allowed : Center → Prop
  | .vertex k => 0 < k ∧ k < l.d
  | .edge j => j < l.d ∧ l.a j = false ∧ l.b j = false

def profile (c : Center) (i : ℕ) : ℕ :=
  match c with
  | .vertex k => if i < k then l.left i else l.right i
  | .edge j => if i < j then l.left i else if i = j then 1 else l.right i

/-- The bound at a single edge ignores possible conflicts with other edges. -/
def floorCost (i : ℕ) : ℕ :=
  if l.a i then l.right i else if l.b i then 2 else 1

/-- All obstructions to an upper budget involve just one or two edges. -/
def CutBounds (budget : ℕ → ℕ) : Prop :=
  ∀ j < l.d, l.floorCost j ≤ budget j ∧
    ∀ i < j, l.left i ≤ budget i ∨ l.right j ≤ budget j

variable {l}

theorem Correct.cutBounds (h : l.Correct w) {budget : ℕ → ℕ}
    (le : ∀ j < l.d, w.count j ≤ budget j) : l.CutBounds budget := by
  intro j hj
  have hjb := le j hj
  have used := h.crosses hj
  by_cases low : w.count j < l.right j
  · obtain ⟨ha, hb, earlier⟩ := h.low_right hj low
    refine ⟨?_, fun i hi => .inl ((earlier i hi).trans (le i (by omega)))⟩
    simp only [floorCost, ha, Bool.false_eq_true, if_false]
    split
    · next hbj =>
      have : w.count j ≠ 1 := by
        intro he
        have := hb he
        simp [hbj] at this
      omega
    · omega
  · refine ⟨?_, fun _ _ => .inr (by omega)⟩
    unfold floorCost right at *
    split_ifs at * <;> omega

theorem CutBounds.center {budget : ℕ → ℕ} (h : l.CutBounds budget) :
    ∃ c, l.Allowed c ∧ ∀ i < l.d, l.profile c i ≤ budget i := by
  have pos := l.pos
  by_cases one : l.d = 1
  · refine ⟨.edge 0, by simp [Allowed, a, b, one], fun i hi => ?_⟩
    have e : i = 0 := by omega
    subst i
    simpa [profile, floorCost, a, b, one] using (h 0 hi).1
  by_cases bad : ∃ j, j < l.d ∧ budget j < l.left j
  · let j := Nat.find bad
    have spec : j < l.d ∧ budget j < l.left j := Nat.find_spec bad
    have before (i : ℕ) (hi : i < j) : l.left i ≤ budget i := by
      have notBad := Nat.find_min bad hi
      omega
    have after (i : ℕ) (hi : j < i) (hd : i < l.d) : l.right i ≤ budget i :=
      ((h i hd).2 j hi).resolve_left (Nat.not_le.mpr spec.2)
    have single := (h j spec.1).1
    by_cases ha : l.a j = false
    · have hb : l.b j = false := by
        simp [floorCost, left, ha] at single spec
        split at single
        · omega
        · simpa using (by assumption : ¬l.b j = true)
      have he : 1 ≤ budget j := by simpa [floorCost, ha, hb] using single
      refine ⟨.edge j, ⟨spec.1, ha, hb⟩, fun i hi => ?_⟩
      simp only [profile]
      split
      · exact before i (by omega)
      · split
        · subst i; exact he
        · exact after i (by omega) hi
    · have ha : l.a j = true := by simpa using ha
      have hj : 0 < j := (of_decide_eq_true ha : 0 < j ∧ l.kind j ≠ .zero).1
      have here : l.right j ≤ budget j := by simpa [floorCost, ha] using single
      refine ⟨.vertex j, ⟨hj, spec.1⟩, fun i hi => ?_⟩
      simp only [profile]
      split
      · exact before i (by omega)
      · by_cases e : i = j
        · subst i; exact here
        · exact after i (by omega) hi
  · push Not at bad
    refine ⟨.vertex (l.d - 1), ⟨by omega, by omega⟩, fun i hi => ?_⟩
    have hl := bad i hi
    simp only [profile]
    split
    · exact hl
    · have hb : l.b i = false := by simp [b, show ¬i + 1 < l.d by omega]
      simp [right, hb]
      unfold left at hl
      split at hl <;> omega

/-- Every correct word dominates one of the finite list of profiles, on
all edges at once. No upper bound on the length of the input word. -/
theorem Correct.dominates (h : l.Correct w) :
    ∃ c, l.Allowed c ∧ ∀ i < l.d, l.profile c i ≤ w.count i :=
  (h.cutBounds (budget := w.count) (fun _ _ => le_rfl)).center

end Layout

end Q1Grover.PathCX
