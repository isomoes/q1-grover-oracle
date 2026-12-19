import Q1Grover.Minimum.Model

/-! Bit sets indexed by base-`2^n` row tuples. A set bit either exhibits a
word or certifies that the rows all annihilate the same nonzero input. -/
namespace Q1Grover.Borrowed.Minimum.Cert

open BorrowedExample (Rows step cx column)
variable {n : Nat}

def unionBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a ||| unionBits f l

theorem get {α : Type} {f : α → Nat} {l : List α} {k : Nat}
    (h : (unionBits f l).testBit k) : ∃ a ∈ l, (f a).testBit k := by
  induction l with
  | nil => simp [unionBits] at h
  | cons a l ih =>
    simp only [unionBits, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun ha => ⟨a, by simp, ha⟩) fun hl =>
      let ⟨b, hb, e⟩ := ih hl
      ⟨b, List.mem_cons_of_mem _ hb, e⟩

def pack (m : Rows n) : List (Fin n) → Nat
  | [] => 0
  | i :: l => m i * (2^n)^l.length + pack m l

def unitRows (n : Nat) : Rows n := fun i => 2^i.val

def mark (w : Word n) := 1 <<< pack (w.foldl step (unitRows n)) (List.finRange n)

def orbit (ps : List (Equiv.Perm (Fin n))) (w : Word n) :=
  unionBits (fun p => mark (twist w p false false) ||| mark (twist w p false true) |||
    mark (twist w p true false) ||| mark (twist w p true true)) ps

def Small (w : Word n) := Legal w ∧ w.length ≤ 5

instance (w : Word n) : Decidable (Small w) := by
  unfold Small Legal
  infer_instance

def short (ps : List (Equiv.Perm (Fin n))) (ws : List (Word n)) :=
  unionBits (fun w => if Small w then orbit ps w else 0) ws

def dot (n a x : Nat) :=
  (List.finRange n).foldr (fun i b => (a.testBit i.val && x.testBit i.val) ^^ b) false

/-- Cartesian power of a row set. Each shift prepends one high digit. -/
def power (b : Nat) (s : List Nat) : Nat → Nat
  | 0 => 1
  | k+1 => unionBits (fun a => power b s k <<< (a * b^k)) s

def singular (n : Nat) :=
  unionBits (fun x => power (2^n) ((List.range (2^n)).filter
    (fun a => !(dot n a x))) n) (List.range (2^n) |>.filter (· != 0))

def full (n : Nat) := (1 <<< ((2^n)^n)) - 1

structure Chunk (ps : List (Equiv.Perm (Fin n))) where
  mask : Nat
  valid : (∃ ws, short ps ws = mask) ∨ (∃ w ∈ exceptions n, orbit ps w = mask)

def total (ps : List (Equiv.Perm (Fin n))) (cs : List (Chunk ps)) :=
  singular n ||| unionBits Chunk.mask cs

-- The elaborator only suggests a numeral; the equality is checked separately.
macro "cacheMask " t:term : term =>
  `(by run_tac Lean.Elab.Tactic.closeMainGoal `cacheMask (Lean.mkNatLit $t))

end Q1Grover.Borrowed.Minimum.Cert
