import Q1Grover.PathCX
import Mathlib.Data.List.Perm.Subperm

/-! Attainment of the directed-path profiles (§3 of `../path-cx.md`).
Combine with `Correct.dominates` to decide simultaneous per-edge budgets. -/

namespace Q1Grover.PathCX

private theorem untouched {w : List ℕ} {k : ℕ} (h : ∀ i ∈ w, k ≠ i + 1)
    (t : State) : run w t k = t k := by
  induction w generalizing t with
  | nil => rfl
  | cons g w ih =>
    rw [run_cons, ih (fun i hi => h i (by simp [hi]))]
    simp [gate, h g (by simp)]

private def diff (t u : State) : State := fun i => t i ^^ u i

private theorem linear (w : List ℕ) (t u : State) :
    run w (diff t u) = diff (run w t) (run w u) := by
  induction w generalizing t u with
  | nil => rfl
  | cons i w ih =>
    have h : gate i (diff t u) = diff (gate i t) (gate i u) := by
      funext k
      by_cases e : k = i + 1
      · simp only [gate, diff, e, if_true]
        simp only [Bool.xor_assoc]
        rw [Bool.xor_left_comm (u i)]
      · simp [gate, diff, e]
    rw [run_cons, h, ih, run_cons, run_cons]

/-- A descending filtered sweep always reads the original source value. -/
private theorem down (p : ℕ → Bool) (s n : ℕ) (t : State) (i : ℕ) :
    run ((List.range' s n).filter p).reverse t (i + 1) =
      if s ≤ i ∧ i < s + n ∧ p i then t i ^^ t (i + 1) else t (i + 1) := by
  induction n generalizing s with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [List.range'_succ, List.filter_cons]
    by_cases e : s = i
    · subst s
      have he (k : ℕ) (hk : k ≤ i + 1) :
          run ((List.range' (i+1) n).filter p).reverse t k = t k := by
        apply untouched
        intro g hg
        simp only [List.mem_reverse, List.mem_filter, List.mem_range'_1] at hg
        omega
      cases p i <;> simp [run_append, gate, he i (by omega), he (i+1) le_rfl]
    · have rangeEq : (s ≤ i ∧ i < s + (n+1) ∧ p i) ↔
          (s+1 ≤ i ∧ i < s+1+n ∧ p i) := by
        constructor <;> rintro ⟨_, _, hp⟩ <;> exact ⟨by omega, by omega, hp⟩
      rw [if_congr rangeEq rfl rfl]
      cases h : p s <;> simp [run_append, gate, Ne.symm e, ih]

/-- A full ascending sweep computes successive prefix XORs. -/
private theorem up (s n : ℕ) (t y : State) (start : t s = y s)
    (next : ∀ i, s ≤ i → i < s + n → y (i+1) = (y i ^^ t (i+1))) :
    ∀ k, s ≤ k → k ≤ s + n → run (List.range' s n) t k = y k := by
  induction n with
  | zero =>
    intro k h1 h2
    have : k = s := by omega
    simpa [this] using start
  | succ n ih =>
    intro k h1 h2
    have prev := ih (fun i hi hj => next i hi (by omega))
    rw [List.range'_1_concat, run_append, run_cons, run_nil]
    by_cases e : k = s + n + 1
    · have he : run (List.range' s n) t k = t k := by
        apply untouched
        intro g hg
        rw [List.mem_range'_1] at hg
        omega
      simp only [gate, if_pos e, he, prev (s+n) (by omega) le_rfl]
      rw [e, ← next (s+n) (by omega) (by omega)]
    · simp [gate, e, prev k h1 (by omega)]

namespace Layout

variable (l : Layout)

def U (k : ℕ) : List ℕ :=
  let edges := List.range' 0 k
  (edges.filter l.a).reverse ++ edges

def V (s : ℕ) : List ℕ :=
  let edges := List.range' s (l.d - s)
  edges.filter l.b ++ edges.reverse

def Center.k : Center → ℕ
  | .vertex k | .edge k => k

def Center.s : Center → ℕ
  | .vertex k => k
  | .edge j => j + 1

def Center.bridge : Center → List ℕ
  | .vertex _ => []
  | .edge j => [j]

/-- Exactly the ordered lists U, V, (optional center edge), U⁻¹, V⁻¹. -/
def word (c : Center) : List ℕ :=
  l.U c.k ++ l.V c.s ++ c.bridge ++ (l.U c.k).reverse ++ (l.V c.s).reverse

private theorem mem_U {g k : ℕ} (hg : g ∈ l.U k) : g < k := by
  simp [U, List.mem_range'_1] at hg
  tauto

private theorem mem_V {g s : ℕ} (hg : g ∈ l.V s) : s ≤ g := by
  simp only [V, List.mem_append, List.mem_filter, List.mem_reverse, List.mem_range'_1] at hg
  omega

private theorem V_keeps {i s : ℕ} (hi : i ≤ s) (t : State) :
    run (l.V s) t i = t i := by
  apply untouched
  intro g hg
  have := l.mem_V hg
  omega

private theorem U_end {k : ℕ} (hk : k < l.d) (t : State) (ht : l.Legal t) :
    run (l.U k) t k = if k = 0 then t 0 else t 0 ^^ t k := by
  let y : State := fun i => if i = 0 then t 0 else t 0 ^^ t i
  rw [U, run_append]
  apply up 0 k _ y _ _ k (by omega) (by omega)
  · simp [y]
  · intro i _ hi
    rw [down]
    by_cases e : i = 0
    · subst i; simp [y, a]
    · by_cases hz : l.kind i = .zero
      · have he := ht.2 i (by omega) (by omega) hz
        simp [y, a, e, hz, he]
      · simp [y, a, e, hz, show 0 < i by omega, show i < k by omega]

/-- Propagate a single input difference through the inverse right segment. -/
private theorem V_diff {s : ℕ} (hs : s ≤ l.d) (t u : State) (x : Bool)
    (h0 : (t s ^^ u s) = x) (hrest : ∀ i > s, t i = u i)
    (i : ℕ) (hi : s < i) (hd : i ≤ l.d) :
    (run (l.V s).reverse t i ^^ run (l.V s).reverse u i) =
      if l.b (i-1) then false else x := by
  change diff _ _ i = _
  rw [← linear, V, List.reverse_append, List.reverse_reverse, run_append]
  have allOn (j : ℕ) (hj : s ≤ j) (hjd : j ≤ l.d) :
      run (List.range' s (l.d - s)) (diff t u) j = x := by
    apply up s (l.d - s) _ (fun _ => x) h0 _ j hj (by omega)
    intro k hk _
    simp [diff, hrest (k+1) (by omega)]
  cases i with
  | zero => omega
  | succ i =>
    rw [down, allOn i (by omega) (by omega), allOn (i+1) (by omega) hd]
    simp [show s ≤ i by omega, show i < s + (l.d - s) by omega]

private theorem range_count (s n i : ℕ) (p : ℕ → Bool) :
    2 * (((List.range' s n).filter p).count i + (List.range' s n).count i) =
      if s ≤ i ∧ i < s+n then (if p i then 4 else 2) else 0 := by
  by_cases hi : i ∈ List.range' s n
  · rw [if_pos (List.mem_range'_1.mp hi)]
    have hc := List.count_eq_one_of_mem (List.nodup_range' 1) hi
    by_cases hp : p i = true
    · rw [List.count_filter hp, hc, if_pos hp]
    · have he : ((List.range' s n).filter p).count i = 0 := by
        rw [List.count_eq_zero, List.mem_filter]
        exact fun h => hp h.2
      rw [he, hc, if_neg hp]
  · rw [if_neg (fun h => hi (List.mem_range'_1.mpr h)), List.count_eq_zero.mpr hi]
    have he : ((List.range' s n).filter p).count i = 0 := by
      rw [List.count_eq_zero, List.mem_filter]
      exact fun h => hi h.1
    rw [he]

private theorem U_count (k i : ℕ) :
    2 * (l.U k).count i = if i < k then l.left i else 0 := by
  simp only [U, List.count_append, List.count_reverse]
  simpa [left] using range_count 0 k i l.a

private theorem V_count {s : ℕ} (hs : s ≤ l.d) (i : ℕ) :
    2 * (l.V s).count i = if s ≤ i ∧ i < l.d then l.right i else 0 := by
  simp only [V, List.count_append, List.count_reverse]
  simpa [right, Nat.add_sub_of_le hs] using range_count s (l.d-s) i l.b

variable {l} {c : Center}

private theorem indices (hc : l.Allowed c) :
    c.k < l.d ∧ c.k ≤ c.s ∧ c.s ≤ c.k + 1 ∧ c.s ≤ l.d := by
  cases c <;> simp only [Allowed, Center.k, Center.s] at * <;> omega

theorem word_count (hc : l.Allowed c) (i : ℕ) :
    (l.word c).count i = if i < l.d then l.profile c i else 0 := by
  have hk := indices hc
  have hu := l.U_count c.k i
  have hv := l.V_count hk.2.2.2 i
  simp only [word, List.count_append, List.count_reverse]
  cases c <;> simp only [Center.k, Center.s, Center.bridge, profile,
    List.count_cons, List.count_nil, beq_iff_eq] at * <;> split_ifs at * <;> omega

private theorem word_bounded (hc : l.Allowed c) : ∀ i ∈ l.word c, i < l.d := by
  intro i hi
  have h := List.count_pos_iff.mpr hi
  rw [word_count hc] at h
  split at h <;> omega

-- States just after V and just before its inverse, respectively.
private def prepared (l : Layout) (c : Center) (t : State) : State :=
  run (l.V c.s) (run (l.U c.k) t)

private def injected (l : Layout) (c : Center) (t : State) : State :=
  run (l.U c.k).reverse (run c.bridge (l.prepared c t))

private theorem U_keeps (l : Layout) {i k : ℕ} (hi : k < i) (t : State) :
    run (l.U k) t i = t i ∧ run (l.U k).reverse t i = t i := by
  constructor <;> apply untouched
  · intro g hg
    have := l.mem_U hg
    omega
  · intro g hg
    have := l.mem_U (List.mem_reverse.mp hg)
    omega

private theorem bridge_keeps (c : Center) (t : State) {i : ℕ} (h : i ≤ c.k ∨ c.s < i) :
    run c.bridge t i = t i := by
  cases c with
  | vertex => rfl
  | edge j =>
    simp only [Center.k, Center.s] at h
    simp [Center.bridge, gate, show i ≠ j + 1 by omega]

private theorem restored (hc : l.Allowed c) (t : State) {i : ℕ} (hi : i ≤ c.k) :
    l.injected c t i = t i := by
  have h (j : ℕ) (hj : j ≤ c.k) :
      run c.bridge (l.prepared c t) j = run (l.U c.k) t j := by
    rw [bridge_keeps c _ (.inl hj), prepared, l.V_keeps (hj.trans (indices hc).2.1)]
  unfold injected
  rw [agree (l.U c.k).reverse h i hi, undo]

private theorem injected_diff (hc : l.Allowed c) {t : State} (ht : l.Legal t) :
    (l.injected c t c.s ^^ l.prepared c t c.s) = t 0 := by
  cases c with
  | vertex k =>
    have hpos : 0 < k := hc.1
    have hd : k < l.d := hc.2
    simp only [Center.s]
    rw [restored hc t (show k ≤ (Center.vertex k).k from le_rfl), prepared]
    simp [Center.k, Center.s, l.V_keeps le_rfl, l.U_end hd t ht, Nat.ne_of_gt hpos]
    rw [Bool.xor_left_comm]
    simp
  | edge j =>
    have hd : j < l.d := (indices hc).1
    have ctrl : l.prepared (.edge j) t j = t 0 := by
      simp only [prepared, Center.s, Center.k, l.V_keeps (Nat.le_succ j), l.U_end hd t ht]
      by_cases hj : j = 0
      · simp [hj]
      · have hz : l.kind j = .zero := by
          by_contra neq
          have ha : l.a j = true := by simp [a, show 0 < j by omega, neq]
          simp [Allowed, ha] at hc
        simp [hj, ht.2 j (by omega) hd hz]
    simp only [injected, Center.k, Center.s, Center.bridge]
    rw [(l.U_keeps (Nat.lt_succ_self j) _).2]
    simp [gate, ctrl]

private theorem injected_rest (l : Layout) (c : Center) (t : State) (i : ℕ) (hi : c.s < i)
    (hk : c.k ≤ c.s) : l.injected c t i = l.prepared c t i := by
  rw [injected, (l.U_keeps (hk.trans_lt hi) _).2, bridge_keeps c _ (.inr hi)]

private theorem word_run (l : Layout) (c : Center) (t : State) :
    run (l.word c) t = run (l.V c.s).reverse (l.injected c t) := by
  simp only [word, run_append, injected, prepared]

private theorem undo_V_keeps (l : Layout) {i s : ℕ} (hi : i ≤ s) (t : State) :
    run (l.V s).reverse t i = t i := by
  apply untouched
  intro g hg
  have := l.mem_V (List.mem_reverse.mp hg)
  omega

/-- Final difference on all coordinates strictly past the left segment.
The input at `c.s` itself is visible here only in the edge-center case. -/
private theorem word_diff (hc : l.Allowed c) {t : State} (ht : l.Legal t)
    {i : ℕ} (hi : c.k < i) (hd : i ≤ l.d) :
    (run (l.word c) t i ^^ t i) = if l.b (i-1) then false else t 0 := by
  have hk := indices hc
  have diff0 := injected_diff hc ht
  have same (j : ℕ) (hj : c.s < j) := l.injected_rest c t j hj hk.2.1
  have ref : run (l.V c.s).reverse (l.prepared c t) i = t i := by
    rw [prepared, undo, (l.U_keeps hi t).1]
  rw [word_run]
  by_cases e : i = c.s
  · have hb : l.b (i-1) = false := by
      cases c with
      | vertex k => simp only [Center.k, Center.s] at *; omega
      | edge j =>
        subst i
        simpa [Center.s] using (show l.b j = false from hc.2.2)
    rw [if_neg (by simp [hb]), ← ref, e, l.undo_V_keeps le_rfl, l.undo_V_keeps le_rfl]
    exact diff0
  · have result := l.V_diff hk.2.2.2 _ _ (t 0) diff0 same i (by omega) hd
    rw [ref] at result
    exact result

/-- Each allowed center produces a physically bounded word with the prescribed
target and exact restoration of all non-plus intermediates. -/
theorem word_correct (hc : l.Allowed c) : l.Correct (l.word c) := by
  have hk := indices hc
  refine ⟨word_bounded hc, ?_, ?_⟩
  · intro t ht
    have h := word_diff hc ht hk.1 le_rfl
    have hb : l.b (l.d - 1) = false := by simp [b, show ¬l.d - 1 + 1 < l.d by omega]
    apply Bool.xor_left_inj (z := t l.d) |>.mp
    simpa [hb] using h
  · intro t ht i hi hd hkind
    by_cases e : i ≤ c.k
    · rw [word_run, l.undo_V_keeps (e.trans hk.2.1), restored hc t e]
    · have h := word_diff hc ht (Nat.lt_of_not_ge e) hd.le
      have hb : l.b (i-1) = true := by simp [b, Nat.sub_add_cancel hi, hd, hkind]
      apply Bool.xor_left_inj (z := t i) |>.mp
      simpa [hb] using h

/-- A finite exact test for any simultaneous vector of gate budgets. This
includes budgets with zero entries; no search-depth cutoff is assumed. -/
theorem budgets_iff (l : Layout) (budget : ℕ → ℕ) :
    (∃ w, l.Correct w ∧ ∀ i < l.d, w.count i ≤ budget i) ↔
    (∃ c, l.Allowed c ∧ ∀ i < l.d, l.profile c i ≤ budget i) := by
  constructor
  · rintro ⟨w, hw, hb⟩
    obtain ⟨c, hc, hle⟩ := hw.dominates
    exact ⟨c, hc, fun i hi => (hle i hi).trans (hb i hi)⟩
  · rintro ⟨c, hc, hb⟩
    refine ⟨l.word c, word_correct hc, fun i hi => ?_⟩
    rw [word_count hc, if_pos hi]
    exact hb i hi

/-- Infeasibility can always be witnessed by a single edge or an ordered pair. -/
theorem cutBounds_iff (l : Layout) (budget : ℕ → ℕ) :
    l.CutBounds budget ↔ ∃ w, l.Correct w ∧ ∀ i < l.d, w.count i ≤ budget i := by
  refine ⟨fun h => (l.budgets_iff budget).mpr h.center, ?_⟩
  rintro ⟨w, hw, hb⟩
  exact hw.cutBounds hb

/-- The same replacement works simultaneously for gate count and every
natural-valued per-edge price. Permutation is used only for counting. -/
theorem Correct.center_le {w : List ℕ} (h : l.Correct w) :
    ∃ c, l.Allowed c ∧ l.Correct (l.word c) ∧ (l.word c).length ≤ w.length ∧
      ∀ price : ℕ → ℕ, ((l.word c).map price).sum ≤ (w.map price).sum := by
  obtain ⟨c, hc, hle⟩ := h.dominates
  have hp : (l.word c).Subperm w := by
    apply List.subperm_iff_count.mpr
    intro i
    rw [word_count hc]
    split
    · exact hle i (by assumption)
    · exact Nat.zero_le _
  refine ⟨c, hc, word_correct hc, hp.length_le, fun price => ?_⟩
  obtain ⟨u, perm, sub⟩ := List.subperm_iff.mp hp
  obtain ⟨extra, he⟩ := sub.exists_perm_append
  rw [((perm.symm.trans he).map price).sum_eq, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

end Layout

end Q1Grover.PathCX
