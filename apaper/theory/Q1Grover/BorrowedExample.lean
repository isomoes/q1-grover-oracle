import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! Five fixed data wires, with an optional sixth wire. A pair is (control,target).
Both lists of gates and lists of layers are in chronological order.

`cover` reduces arbitrary endpoint-disjoint lists on five wires to 81 layers.
For the lower bound, `forward` and `backward` check a separating predicate
on 2 × 81² pairs of layers. By `involution`, a four-layer circuit would give
one midpoint classified both ways. `column_run` connects row-mask arithmetic
to the same circuit on Boolean inputs. -/

namespace Q1Grover.BorrowedExample

abbrev Layer (n : Nat) := List (Fin n × Fin n)
abbrev Rows (n : Nat) := Fin n → Nat
abbrev Bits (n : Nat) := Fin n → Bool
variable {n : Nat}

def endpoints (l : Layer n) := l.flatMap fun g => [g.1, g.2]
abbrev Matching (l : Layer n) := (endpoints l).Nodup

/-- Each bit position runs an independent copy of the same CNOT. -/
def cx (x : Rows n) (g : Fin n × Fin n) : Rows n :=
  fun i => if i == g.2 then x i ^^^ x g.1 else x i

def step (x : Rows n) (l : Layer n) := l.foldl cx x

def stepBit (x : Bits n) (l : Layer n) : Bits n :=
  l.foldl (fun y g i => if i == g.2 then y i ^^ y g.1 else y i) x

def run (x : Bits n) (ls : List (Layer n)) := ls.foldl stepBit x

def initial : Rows 5 := fun i => 2 ^ i.val
def five {α : Type} (a b c d e : α) (i : Fin 5) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def matrix : Rows 5 := five 22 5 6 23 24

/-- All ordered single gates; pairs of disjoint gates in increasing control order. -/
def gates : Layer 5 :=
  (List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (· != i)).map (i, ·)

def layers : List (Layer 5) :=
  [] :: gates.flatMap fun g =>
    [g] :: (gates.filter fun h =>
      g.1 < h.1 && g.1 != h.2 && g.2 != h.1 && g.2 != h.2).map fun h => [g,h]

set_option maxHeartbeats 4000000

theorem layer_count : layers.length = 81 ∧ layers.Nodup ∧
    ∀ l ∈ layers, Matching l := by decide +kernel

/-- A Boolean separator certificate. Its values away from the two sets of
midpoints are immaterial. Each branch only examines one row mask. -/
def side (x : Rows 5) : Bool :=
  x 4 == 16 || x 3 == 8 || x 2 == 4 ||
  (if x 1 == 2 then
    x 3 != 23 && x 0 != 22 &&
    (x 4 != 24 || x 2 != 6 || (x 3 != 17 && x 3 != 15 && x 3 != 1))
  else
    x 0 == 1 && x 3 != 23 && x 1 != 5 &&
    (if x 4 == 24 then
      x 3 != 15 && x 3 != 22 && x 1 != 29 && x 3 != 20 && x 3 != 17 && x 2 != 30
    else
      x 2 != 6 || x 4 == 17 || x 4 == 22 || x 4 == 8 || (x 3 == 9 && x 4 != 30)))

def check (x : Rows 5) (b : Bool) : Bool :=
  layers.all fun a => layers.all fun c => side (step (step x a) c) == b

theorem forward : check initial true = true := by decide +kernel
theorem backward : check matrix false = true := by decide +kernel

private theorem small {l : Layer 5} (h : Matching l) : l.length ≤ 2 := by
  have card := h.length_le_card
  have len : (endpoints l).length = 2 * l.length := by
    clear card h
    induction l with
    | nil => rfl
    | cons g l ih =>
      change (endpoints l).length + 2 = 2 * (l.length + 1)
      omega
  rw [len, Fintype.card_fin] at card
  omega

private theorem swap {g h : Fin n × Fin n} (m : Matching [g,h]) (x : Rows n) :
    cx (cx x g) h = cx (cx x h) g := by
  simp [Matching, endpoints] at m
  funext i
  simp only [cx, beq_iff_eq]
  split_ifs <;> grind

private theorem cancel (g : Fin n × Fin n) (m : g.1 ≠ g.2) (x : Rows n) :
    cx (cx x g) g = x := by
  funext i
  by_cases e : i = g.2 <;> simp [cx, e, m, Nat.xor_assoc]

theorem involution (l : Layer 5) (m : Matching l) (x : Rows 5) :
    step (step x l) l = x := by
  have bound := small m
  match l with
  | [] => rfl
  | [g] => exact cancel g (by simpa [Matching, endpoints] using m) x
  | [g,h] =>
    have s := swap m x
    simp [Matching, endpoints] at m
    change cx (cx (cx (cx x g) h) g) h = x
    rw [s, cancel g (by tauto), cancel h (by tauto)]
  | _ :: _ :: _ :: _ => simp at bound

private theorem singles : ∀ i j : Fin 5, Matching [(i,j)] → [(i,j)] ∈ layers := by
  decide +kernel

private theorem doubles : ∀ i j k t : Fin 5, Matching [(i,j),(k,t)] →
    [(i,j),(k,t)] ∈ layers ∨ [(k,t),(i,j)] ∈ layers := by decide +kernel

/-- Completeness up to reordering disjoint gates, for every input matrix. -/
theorem cover (l : Layer 5) (m : Matching l) :
    ∃ a ∈ layers, ∀ x, step x l = step x a := by
  have bound := small m
  match l with
  | [] => exact ⟨[], by simp [layers], fun _ => rfl⟩
  | [g] => exact ⟨[g], singles _ _ m, fun _ => rfl⟩
  | [g,h] =>
    rcases doubles _ _ _ _ m with e | e
    · exact ⟨[g,h], e, fun _ => rfl⟩
    · exact ⟨[h,g], e, swap m⟩
  | _ :: _ :: _ :: _ => simp at bound

private theorem checked {x : Rows 5} {b : Bool} (ok : check x b = true)
    {a c : Layer 5} (ha : Matching a) (hc : Matching c) :
    side (step (step x a) c) = b := by
  obtain ⟨u,hu,eu⟩ := cover a ha
  obtain ⟨v,hv,ev⟩ := cover c hc
  rw [eu, ev]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok u hu) v hv)

theorem no_intersection {a b c d : Layer 5}
    (ha : Matching a) (hb : Matching b) (hc : Matching c) (hd : Matching d) :
    step (step initial a) b ≠ step (step matrix d) c := by
  intro eq
  have yes := checked forward ha hb
  rw [eq, checked backward hd hc] at yes
  contradiction

/-- Explicit action of the five row masks; wire 0 is the least significant bit. -/
def target (x : Bits 5) : Bits 5 :=
  five (x 1 ^^ x 2 ^^ x 4) (x 0 ^^ x 2) (x 1 ^^ x 2)
    (x 0 ^^ x 1 ^^ x 2 ^^ x 4) (x 3 ^^ x 4)

def data : List (Layer 5) :=
  [[(1,2),(3,4)], [(0,3),(2,4)], [(0,1)], [(2,1),(4,3)], [(3,0),(2,4)]]

def borrowed : List (Layer 6) :=
  [[(1,2),(3,4),(0,5)], [(0,3),(2,4),(5,1)],
   [(2,1),(4,3),(0,5)], [(3,0),(2,4),(5,1)]]

theorem data_valid : data.length = 5 ∧ ∀ l ∈ data, Matching l := by decide +kernel
theorem borrowed_valid : borrowed.length = 4 ∧ ∀ l ∈ borrowed, Matching l := by
  decide +kernel

private theorem five_eta (x : Bits 5) : five (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  funext i
  fin_cases i <;> rfl

theorem data_correct (x : Bits 5) : run x data = target x := by
  have test : ∀ a b c d e : Bool, ∀ i : Fin 5,
      run (five a b c d e) data i = target (five a b c d e) i := by decide +kernel
  simpa only [five_eta x] using funext (test (x 0) (x 1) (x 2) (x 3) (x 4))

def extend (x : Bits 5) (y : Bool) : Bits 6 :=
  fun i => if h : i.val < 5 then x ⟨i.val,h⟩ else y

/-- Strict return for either initial value, and data independent of that value. -/
theorem borrowed_correct (x : Bits 5) (y : Bool) :
    run (extend x y) borrowed = extend (target x) y := by
  have test : ∀ a b c d e z : Bool, ∀ i : Fin 6,
      run (extend (five a b c d e) z) borrowed i =
      extend (target (five a b c d e)) z i := by decide +kernel
  simpa only [five_eta x] using funext (test (x 0) (x 1) (x 2) (x 3) (x 4) y)

def column (x : Rows n) (j : Nat) : Bits n := fun i => (x i).testBit j

theorem column_step (x : Rows n) (j : Nat) (l : Layer n) :
    column (step x l) j = stepBit (column x j) l := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    change column (step (cx x g) l) j = stepBit (stepBit (column x j) [g]) l
    rw [ih]
    congr 1
    funext i
    by_cases h : i = g.2 <;> simp [column, cx, stepBit, h, Nat.testBit_xor]

theorem column_run (x : Rows n) (j : Nat) (ls : List (Layer n)) :
    column (ls.foldl step x) j = run (column x j) ls := by
  induction ls generalizing x with
  | nil => rfl
  | cons g ls ih =>
    rw [List.foldl_cons, ih, column_step]
    rfl

theorem data_matrix : data.foldl step initial = matrix := by
  funext i
  fin_cases i <;> rfl

theorem matrix_column (j : Nat) : column matrix j = target (column initial j) := by
  rw [← data_matrix, column_run, data_correct]

/-- Correctness on arbitrary input labels forces the computed matrix to be M. -/
theorem forced_matrix {ls : List (Layer 5)} (h : ∀ x, run x ls = target x) :
    ls.foldl step initial = matrix := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro j
  change column (ls.foldl step initial) j i = column matrix j i
  rw [column_run, h, matrix_column]

theorem no_four {a b c d : Layer 5}
    (ha : Matching a) (hb : Matching b) (hc : Matching c) (hd : Matching d) :
    ¬ ∀ x, run x [a,b,c,d] = target x := by
  intro eq
  apply no_intersection ha hb hc hd
  rw [← forced_matrix eq]
  simp only [List.foldl_cons, List.foldl_nil, involution d hd, involution c hc]

private theorem pad (ls : List (Layer 5)) (k : Nat) (x : Bits 5) :
    run x (ls ++ List.replicate k []) = run x ls := by
  unfold run
  rw [List.foldl_append]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

theorem data_lower_bound (ls : List (Layer 5))
    (legal : ∀ l ∈ ls, Matching l) (correct : ∀ x, run x ls = target x) :
    5 ≤ ls.length := by
  by_contra short
  let padded := ls ++ List.replicate (4 - ls.length) []
  have size : padded.length = 4 := by simp [padded]; omega
  have ok : ∀ l ∈ padded, Matching l := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact legal l h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact List.nodup_nil
  have same : ∀ x, run x padded = target x := fun x => (pad ls _ x).trans (correct x)
  generalize padded = p at size ok same
  match p with
  | [a,b,c,d] =>
    exact no_four (ok a (by simp)) (ok b (by simp)) (ok c (by simp))
      (ok d (by simp)) same
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at size

/-- The data optimum is five. A freely initialized sixth wire suffices for four. -/
theorem separation :
    (data.length = 5 ∧ ∀ l ∈ data, Matching l) ∧
    (∀ x, run x data = target x) ∧
    (borrowed.length = 4 ∧ ∀ l ∈ borrowed, Matching l) ∧
    (∀ x y, run (extend x y) borrowed = extend (target x) y) ∧
    (∀ ls : List (Layer 5), (∀ l ∈ ls, Matching l) →
      (∀ x, run x ls = target x) → 5 ≤ ls.length) :=
  ⟨data_valid, data_correct, borrowed_valid, borrowed_correct, data_lower_bound⟩

/-- info: 'Q1Grover.BorrowedExample.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separation

/-- info: 'Q1Grover.BorrowedExample.layer_count' does not depend on any axioms -/
#guard_msgs in
#print axioms layer_count

end Q1Grover.BorrowedExample
