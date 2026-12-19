import Q1Grover.BorrowedFiveCostCheck
import Q1Grover.BorrowedObservationMask
import Q1Grover.BorrowedCost

/-! Exact data-only five-layer gate cost for the five-wire target. -/
namespace Q1Grover.BorrowedExample
namespace FiveCost

def Legal (l : Layer 5) := ∀ g ∈ l, g.1 ≠ g.2

private theorem checked {b : Bool} {n : Nat} {x : Rows 5}
    (h : checkBall b (n+1) x = true) :
    near x = b ∧ ∀ g : Fin 5 × Fin 5, g.1 ≠ g.2 → checkBall b n (cx x g) = true := by
  change ((near x == b) && eval (expand (fast b n)) x) = true at h
  rw [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,expand_sound h.2⟩

theorem undo {l : Layer 5} (h : Legal l) (x : Rows 5) : step (step x l) l.reverse = x := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    have tail : Legal l := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have single : Matching [g] := by
      have ne := h g (by simp)
      simp [Matching,endpoints,ne]
    rw [List.reverse_cons]
    change step (step (cx x g) l) (l.reverse ++ [g]) = x
    rw [show ∀ y, step y (l.reverse ++ [g]) = step (step y l.reverse) [g] from
      fun _ => List.foldl_append,ih tail]
    exact involution [g] single x

theorem ball {l : Layer 5} {x : Rows 5} {n : Nat} {b : Bool}
    (ok : checkBall b n x = true) (h : Legal l) (bound : l.length ≤ n) :
    near (step x l) = b := by
  induction l generalizing n x with
  | nil =>
    cases n with
    | zero => exact beq_iff_eq.mp ok
    | succ n => exact (checked ok).1
  | cons g l ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      have hit := (checked ok).2 g (h g (by simp))
      exact ih hit (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by simpa using bound)

/-- Follow at most n forward gates. Once n is spent, the remaining
suffix can be undone from its output in at most three steps. -/
theorem separate {l : Layer 5} {x : Rows 5} {n : Nat}
    (ok : checkBall true n x = true) (h : Legal l) (bound : l.length ≤ n + 3)
    (back : checkBall false 3 (step x l) = true) : False := by
  induction n generalizing l x with
  | zero =>
    have t := ball (l := l.reverse) back (fun a ha => h a (List.mem_reverse.mp ha))
      (by simpa using bound)
    rw [undo h] at t
    have yes : near x = true := beq_iff_eq.mp ok
    exact Bool.noConfusion (yes.symm.trans t)
  | succ n ih =>
    cases l with
    | nil =>
      have yes : near x = true := (checked ok).1
      have no : near x = false := (checked (n := 2) back).1
      exact Bool.noConfusion (yes.symm.trans no)
    | cons g l =>
      have hit := (checked ok).2 g (h g (by simp))
      exact ih hit (l := l) (fun a ha => h a (List.mem_cons_of_mem _ ha))
        (by simp at bound; omega) back

/-- The lower bound holds even for a serial list of arbitrary depth. -/
theorem serial_lower {l : Layer 5} (h : Legal l) (eq : ∀ s, stepBit s l = target s) :
    8 ≤ l.length := by
  have mask : step initial l = matrix := forced_matrix (ls := [l]) eq
  by_contra bad
  apply separate from_id h (by omega)
  rw [mask]
  exact from_target

theorem serialize (M : Borrowed.Layer (Fin 5)) :
    ∃ l : Layer 5, Legal l ∧ l.length = M.cost ∧ ∀ s, stepBit s l = M.act s := by
  obtain ⟨l,hl,rel⟩ := Borrowed.Cut.inside_exists (e := id) (fun _ _ e => e) M
  have mem (i j : Fin 5) : M.gate i j ↔ (i,j) ∈ l := rel i j
  obtain ⟨N,g,act⟩ := as_relation l (layer_count.2.2 _ hl)
  have same : M.gate = N.gate := funext fun i => funext fun j =>
    propext ((mem i j).trans (g i j).symm)
  have mn : M = N := by cases M; cases N; simp_all
  have size : ∀ u ∈ layers, (u : Layer 5).Nodup := by decide +kernel
  have edges : M.edges = l.toFinset := by ext i; simp [mem]
  refine ⟨l,fun a ha => Borrowed.Layer.ne ((mem _ _).mpr ha),?_,?_⟩
  · rw [Borrowed.Layer.cost,edges,List.toFinset_card_of_nodup (size l hl)]
  intro s
  rw [mn,act]

theorem Legal.append {l r : Layer 5} (a : Legal l) (b : Legal r) : Legal (l ++ r) :=
  fun g h => (List.mem_append.mp h).elim (a g) (b g)

theorem layer_of_table (l : Layer 5) (h : Matching l) :
    ∃ M : Borrowed.Layer (Fin 5), M.cost = l.toFinset.card ∧ ∀ s, M.act s = stepBit s l := by
  obtain ⟨M,g,a⟩ := as_relation l h
  have edges : M.edges = l.toFinset := by ext i; simp [g]
  exact ⟨M,by rw [Borrowed.Layer.cost,edges],a⟩

end FiveCost
open FiveCost

theorem five_cost_upper :
    ∃ L U E V R : Borrowed.Layer (Fin 5),
      (∀ s, R.act (V.act (E.act (U.act (L.act s)))) = target s) ∧
      L.cost + U.cost + E.cost + V.cost + R.cost = 8 := by
  obtain ⟨L,lc,l⟩ := layer_of_table [(0,1)] (by decide)
  obtain ⟨U,uc,u⟩ := layer_of_table [(1,2),(3,4)] (by decide)
  obtain ⟨E,ec,e⟩ := layer_of_table [(2,3)] (by decide)
  obtain ⟨V,vc,v⟩ := layer_of_table [(0,2),(4,3)] (by decide)
  obtain ⟨R,rc,r⟩ := layer_of_table [(2,1),(3,0)] (by decide)
  refine ⟨L,U,E,V,R,?_,?_⟩
  · intro s
    rw [r,v,e,u,l]
    have test : ∀ a b c d e : Bool, ∀ i : Fin 5,
        run (five a b c d e) [[(0,1)],[(1,2),(3,4)],[(2,3)],[(0,2),(4,3)],[(2,1),(3,0)]] i =
          target (five a b c d e) i := by decide +kernel
    have eta : five (s 0) (s 1) (s 2) (s 3) (s 4) = s := by funext i; fin_cases i <;> rfl
    have t := funext (test (s 0) (s 1) (s 2) (s 3) (s 4))
    rw [eta] at t
    exact t
  rw [lc,uc,ec,vc,rc]
  decide +kernel

theorem five_cost_lower (L U E V R : Borrowed.Layer (Fin 5))
    (eq : ∀ s, R.act (V.act (E.act (U.act (L.act s)))) = target s) :
    8 ≤ L.cost + U.cost + E.cost + V.cost + R.cost := by
  obtain ⟨l,hl,lc,ls⟩ := serialize L
  obtain ⟨u,hu,uc,us⟩ := serialize U
  obtain ⟨e,he,ec,es⟩ := serialize E
  obtain ⟨v,hv,vc,vs⟩ := serialize V
  obtain ⟨r,hr,rc,rs⟩ := serialize R
  have legal := (((hl.append hu).append he).append hv).append hr
  have app (x : Bits 5) (a b : Layer 5) : stepBit x (a ++ b) = stepBit (stepBit x a) b :=
    List.foldl_append
  have bound := serial_lower legal (by
    intro s
    simp only [app,ls,us,es,vs,rs,eq])
  simpa only [List.length_append,lc,uc,ec,vc,rc] using bound

end Q1Grover.BorrowedExample
