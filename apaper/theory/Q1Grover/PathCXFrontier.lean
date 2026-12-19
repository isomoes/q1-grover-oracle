import Q1Grover.PathCXConstruction

/-! Exact Pareto frontier from §6 of `../path-cx.md`. A gap is indexed by
its first and last *edge*, so the two marker positions are `u` and `v+1`.
An edge with cost strictly below its right (left) bound pins all costs
strictly before (after) it. A gap has both pins and pays the local minimum
between them. -/

namespace Q1Grover.PathCX.Layout

variable (l : Layout)

/-- Successive Z, P markers after deleting the borrowed wires. The control
and target are markers by definition of `a` and `b`. -/
structure Gap (u v : ℕ) : Prop where
  ordered : u ≤ v
  last : v < l.d
  start : l.a u = false
  stop : l.b v = false
  noZero : ∀ i, u < i → i ≤ v → l.a i = true
  noPlus : ∀ i, u ≤ i → i < v → l.b i = true

/-- The marker characterization uses actual relay types and excludes any
condition on `kind` at the two physical endpoints. -/
theorem gap_iff (u v : ℕ) : l.Gap u v ↔
    u ≤ v ∧ v < l.d ∧ (u = 0 ∨ l.kind u = .zero) ∧
    (v + 1 = l.d ∨ l.kind (v + 1) = .plus) ∧
    ∀ i, u < i → i ≤ v → l.kind i = .borrowed := by
  constructor
  · intro h
    refine ⟨h.ordered, h.last, ?_, ?_, ?_⟩
    · by_cases e : u = 0
      · exact .inl e
      · exact .inr (by simpa [a, Nat.pos_of_ne_zero e] using h.start)
    · by_cases e : v + 1 = l.d
      · exact .inl e
      · have := h.last
        exact .inr (by simpa [b, show v + 1 < l.d by omega] using h.stop)
    · intro i lo hi
      have hz := (of_decide_eq_true (h.noZero i lo hi) : 0 < i ∧ l.kind i ≠ .zero).2
      have hp := h.noPlus (i - 1) (by omega) (by omega)
      simp only [b, show i - 1 + 1 = i by omega, decide_eq_true_eq] at hp
      cases e : l.kind i <;> simp [e] at hz hp ⊢
  · rintro ⟨ord, bound, start, stop, relays⟩
    refine ⟨ord, bound, ?_, ?_, ?_, ?_⟩
    · rcases start with e | e <;> simp [a, e]
    · rcases stop with e | e <;> simp [b, e]
    · intro i lo hi
      simp [a, show 0 < i by omega, relays i lo hi]
    · intro i lo hi
      simp [b, show i + 1 < l.d by omega, relays (i+1) (by omega) (by omega)]

/-- Pick the first borrowed wire if the two markers are not neighbors. -/
def gapCenter (u v : ℕ) : Center :=
  if u = v then .edge u else .vertex (u + 1)

/-- Minimality of the count vector of a correct word, over all correct words. -/
def Pareto (w : List ℕ) : Prop :=
  l.Correct w ∧ ∀ t, l.Correct t → (∀ i < l.d, t.count i ≤ w.count i) →
    ∀ i < l.d, t.count i = w.count i

variable {l} {u v i : ℕ}

theorem Gap.allowed (h : l.Gap u v) : l.Allowed (gapCenter u v) := by
  have := h.ordered
  have := h.last
  unfold gapCenter
  split
  · subst v
    exact ⟨h.last, h.start, h.stop⟩
  · exact ⟨by omega, by omega⟩

private theorem profile_le_four (l : Layout) (c : Center) (i : ℕ) : l.profile c i ≤ 4 := by
  cases c <;> simp only [profile, left, right] <;> split_ifs <;> omega

private theorem gap_before (l : Layout) {u v i : ℕ} (hi : i < u) :
    l.profile (gapCenter u v) i = l.left i := by
  simp only [gapCenter]
  split <;> simp [profile, hi, show i < u + 1 by omega]

private theorem gap_after (l : Layout) {u v i : ℕ} (hi : u < i) :
    l.profile (gapCenter u v) i = l.right i := by
  simp only [gapCenter]
  split <;> simp only [profile] <;> split_ifs <;> first | rfl | omega

private theorem Gap.floor (h : l.Gap u v) (hu : u ≤ i) (hv : i ≤ v) :
    l.profile (gapCenter u v) i = l.floorCost i := by
  by_cases he : u = v
  · have : u = i := by omega
    subst v i
    simp [gapCenter, profile, floorCost, h.start, h.stop]
  by_cases eq : u = i
  · subst i
    simp [gapCenter, he, profile, floorCost, left, h.start, h.noPlus u le_rfl (by omega)]
  have lt : u < i := by omega
  rw [gap_after l lt]
  simp [floorCost, h.noZero i lt hv]

private theorem Gap.left_pin (h : l.Gap u v) :
    l.profile (gapCenter u v) u < l.right u := by
  rw [h.floor le_rfl h.ordered]
  by_cases he : u = v
  · subst v; simp [floorCost, right, h.start, h.stop]
  · simp [floorCost, right, h.start, h.noPlus u le_rfl (lt_of_le_of_ne h.ordered he)]

private theorem Gap.right_pin (h : l.Gap u v) :
    l.profile (gapCenter u v) v < l.left v := by
  rw [h.floor h.ordered le_rfl]
  by_cases he : u = v
  · subst v; simp [floorCost, left, h.start, h.stop]
  · simp [floorCost, left, right, h.stop, h.noZero v (lt_of_le_of_ne h.ordered he) le_rfl]

/-- The two end edges force the outer segments; the intervening edges
have no slack even under the single-edge conditions alone. -/
theorem Gap.pareto (h : l.Gap u v) : l.Pareto (l.word (gapCenter u v)) := by
  refine ⟨word_correct h.allowed, ?_⟩
  intro t ht hle
  have le (j : ℕ) (hj : j < l.d) : t.count j ≤ l.profile (gapCenter u v) j := by
    simpa only [word_count h.allowed, if_pos hj] using hle j hj
  have hu := h.ordered.trans_lt h.last
  have cuts := ht.cutBounds (budget := t.count) (fun _ _ => le_rfl)
  intro j hj
  refine le_antisymm (hle j hj) ?_
  rw [word_count h.allowed, if_pos hj]
  by_cases before : j < u
  · rw [gap_before l before]
    exact ((cuts u hu).2 j before).resolve_right
      (Nat.not_le.mpr ((le u hu).trans_lt h.left_pin))
  by_cases after : v < j
  · rw [gap_after l (h.ordered.trans_lt after)]
    exact ((cuts j hj).2 v after).resolve_left
      (Nat.not_le.mpr ((le v h.last).trans_lt h.right_pin))
  rw [h.floor (by omega) (by omega)]
  exact (cuts j hj).1

/-- The first edge of a gap is the last edge strictly below its right
bound. From there the next P marker is unique. -/
theorem Gap.unique {x y : ℕ} (h : l.Gap u v) (g : l.Gap x y)
    (eq : ∀ j < l.d, l.profile (gapCenter u v) j = l.profile (gapCenter x y) j) :
    u = x ∧ v = y := by
  have same : u = x := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · have bad := g.left_pin
      rw [← eq x (g.ordered.trans_lt g.last), gap_after l lt] at bad
      exact (lt_irrefl _) bad
    · have bad := h.left_pin
      rw [eq u (h.ordered.trans_lt h.last), gap_after l gt] at bad
      exact (lt_irrefl _) bad
  subst x
  refine ⟨rfl, ?_⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have bad := g.noPlus v h.ordered lt
    simp [h.stop] at bad
  · have bad := h.noPlus y g.ordered gt
    simp [g.stop] at bad

/-- Around a vertex k, find the first edge t ≥ k ending in P, the last
Z source u up to t, and then the first P destination from u. Between
k and t the vertex pays four on the right; between u and k it pays
four on the left, except at u. This gap can only improve its counts. -/
private theorem refine_vertex (l : Layout) {k : ℕ} (hk : k < l.d) :
    ∃ x y, l.Gap x y ∧ ∀ i < l.d,
      l.profile (gapCenter x y) i ≤ l.profile (.vertex k) i := by
  have endP : ∃ t, k ≤ t ∧ t < l.d ∧ l.b t = false :=
    ⟨l.d - 1, by omega, by omega, by simp [b, show ¬l.d - 1 + 1 < l.d by omega]⟩
  let t := Nat.find endP
  have ht : k ≤ t ∧ t < l.d ∧ l.b t = false := Nat.find_spec endP
  let x := Nat.findGreatest (fun j => l.a j = false) t
  have hx : x ≤ t := Nat.findGreatest_le t
  have ax : l.a x = false :=
    Nat.findGreatest_spec (P := fun j => l.a j = false) (Nat.zero_le t) (by simp [a])
  have noZ (j : ℕ) (lo : x < j) (hi : j ≤ t) : l.a j = true := by
    by_contra! bad
    have : j ≤ x := Nat.le_findGreatest (P := fun j => l.a j = false) hi
      (by simpa using bad)
    omega
  have nextP : ∃ j, x ≤ j ∧ l.b j = false := ⟨t, hx, ht.2.2⟩
  let y := Nat.find nextP
  have hy : x ≤ y ∧ l.b y = false := Nat.find_spec nextP
  have yt : y ≤ t := Nat.find_min' nextP ⟨hx, ht.2.2⟩
  have gap : l.Gap x y := by
    refine ⟨hy.1, by omega, ax, hy.2, fun j lo hi => noZ j lo (hi.trans yt), ?_⟩
    intro j lo hi
    have bad := Nat.find_min nextP hi
    simpa [lo] using bad
  refine ⟨x, y, gap, ?_⟩
  intro j hj
  change l.profile (gapCenter x y) j ≤ (if j < k then l.left j else l.right j)
  by_cases low : j < k
  · rw [if_pos low]
    rcases lt_trichotomy j x with before | eq | after
    · exact le_of_eq (gap_before l before)
    · subst j
      rw [gap.floor le_rfl hy.1]
      simp [floorCost, left, ax]
      split <;> omega
    · rw [left, if_pos (noZ j after (by omega))]
      exact profile_le_four l _ _
  · rw [if_neg low]
    by_cases mid : j < t
    · have bad := Nat.find_min endP mid
      have bj : l.b j = true := by simpa [show k ≤ j by omega, hj] using bad
      rw [right, if_pos bj]
      exact profile_le_four l _ _
    by_cases after : x < j
    · exact le_of_eq (gap_after l after)
    · have eq : x = j := by omega
      subst j
      exact gap.left_pin.le

/-- Every correct word weakly dominates a gap profile. -/
theorem Correct.dominates_gap {w : List ℕ} (h : l.Correct w) :
    ∃ x y, l.Gap x y ∧ ∀ j < l.d, l.profile (gapCenter x y) j ≤ w.count j := by
  obtain ⟨c, hc, le⟩ := h.dominates
  cases c with
  | vertex k =>
    obtain ⟨x, y, gap, better⟩ := refine_vertex l hc.2
    exact ⟨x, y, gap, fun j hj => (better j hj).trans (le j hj)⟩
  | edge j =>
    refine ⟨j, j, ⟨le_rfl, hc.1, hc.2.1, hc.2.2, by intros; omega, by intros; omega⟩, ?_⟩
    simpa [gapCenter] using le

/-- The compact list is exact for arbitrary word length and path length. -/
theorem pareto_iff {w : List ℕ} (h : l.Correct w) :
    l.Pareto w ↔ ∃ x y, l.Gap x y ∧
      ∀ j < l.d, w.count j = l.profile (gapCenter x y) j := by
  constructor
  · intro hw
    obtain ⟨x, y, gap, better⟩ := h.dominates_gap
    have eq := hw.2 _ (word_correct gap.allowed) (fun j hj => by
      rw [word_count gap.allowed, if_pos hj]
      exact better j hj)
    exact ⟨x, y, gap, fun j hj => by
      simpa only [word_count gap.allowed, if_pos hj] using (eq j hj).symm⟩
  · rintro ⟨x, y, gap, eq⟩
    have same (j : ℕ) (hj : j < l.d) : w.count j = (l.word (gapCenter x y)).count j := by
      rw [eq j hj, word_count gap.allowed, if_pos hj]
    refine ⟨h, ?_⟩
    intro t ht le j hj
    rw [same j hj]
    exact gap.pareto.2 t ht (fun i hi => (le i hi).trans_eq (same i hi)) j hj

end Q1Grover.PathCX.Layout
