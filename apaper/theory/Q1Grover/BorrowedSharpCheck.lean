import Q1Grover.BorrowedFiveCost

/-! A radius-four separator for the seventh five-wire orbit in the census.
The lower bound allows an arbitrary serial order and any depth. -/
namespace Q1Grover.Borrowed.Sharp

open BorrowedExample (Rows initial five step stepBit cx column column_step)
open BorrowedExample.FiveCost (Legal Pred5 expand eval expand_sound)

def target (s : State (Fin 5)) : State (Fin 5) :=
  five (s 2 ^^ s 3) (s 0 ^^ s 1 ^^ s 2 ^^ s 3 ^^ s 4)
    (s 1 ^^ s 3 ^^ s 4) (s 2 ^^ s 3 ^^ s 4) (s 3 ^^ s 4)

def matrix : Rows 5 := five 12 31 26 28 24

theorem matrix_column (j : Nat) : column matrix j = target (column initial j) := by
  have masks : matrix = five (initial 2 ^^^ initial 3)
      (initial 0 ^^^ initial 1 ^^^ initial 2 ^^^ initial 3 ^^^ initial 4)
      (initial 1 ^^^ initial 3 ^^^ initial 4) (initial 2 ^^^ initial 3 ^^^ initial 4)
      (initial 3 ^^^ initial 4) := rfl
  rw [masks]
  funext i
  fin_cases i <;> simp [column,target,five,Nat.testBit_xor]

/-- Only values within four gates of one of the two matrices matter. -/
def side (a b c d e : Nat) : Bool :=
  a == 1 ||
  (if b == 2 then
     if a == 12 then d != 28 && (e == 16 || c == 4 || c == 13 || d == 8 || d == 13)
     else c != 26 && (d != 28 ||
       (if c == 29 then e == 16 else c != 5 || e == 16 || e == 20 || e == 21))
   else if c == 4 then
     if a == 12 then e == 16
     else b != 31 || d == 8 || e == 16 || a == 5 || a == 29 || a == 13 || a == 21
   else if e == 16 then
     c != 26 && (b != 31 || a == 17 || a == 29 || a == 9 || a == 21 || a == 25 || a == 13)
   else d == 8 && c != 26 &&
     (if b == 31 then a == 29 || a == 13 || a == 25 || e == 25 || (a == 9 && c != 5)
      else a != 12 && (a != 20 || e != 24)))

def check (v : Bool) : Nat → Pred5
  | 0 => fun a b c d e => side a b c d e == v
  | n+1 => fun a b c d e => side a b c d e == v && expand (check v n) a b c d e

set_option maxHeartbeats 8000000 in
theorem forward : eval (check true 4) initial = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem backward : eval (check false 4) matrix = true := by decide +kernel

theorem checked {l : BorrowedExample.Layer 5} {x : Rows 5} {n : Nat} {v : Bool}
    (ok : eval (check v n) x = true) (h : Legal l) (len : l.length ≤ n) :
    eval side (step x l) = v := by
  induction n generalizing l x with
  | zero =>
    have e : l = [] := by simpa using len
    subst l
    exact beq_iff_eq.mp ok
  | succ n ih =>
    change ((eval side x == v) && eval (expand (check v n)) x) = true at ok
    rw [Bool.and_eq_true,beq_iff_eq] at ok
    cases l with
    | nil => exact ok.1
    | cons g l =>
      exact ih (l := l) (x := cx x g) (expand_sound ok.2 g (h g (by simp)))
        (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by simpa using len)

theorem serial_lower {l : BorrowedExample.Layer 5} (h : Legal l)
    (eq : ∀ s, stepBit s l = target s) : 9 ≤ l.length := by
  have masks : step initial l = matrix := by
    funext i
    apply Nat.eq_of_testBit_eq
    intro j
    change column (step initial l) j i = column matrix j i
    rw [column_step,eq,matrix_column]
  by_contra short
  have front : Legal (l.take 4) := fun g hg => h g (List.mem_of_mem_take hg)
  have back : Legal (l.drop 4) := fun g hg => h g (List.mem_of_mem_drop hg)
  have yes := checked forward front (by simp)
  have no := checked (l := (l.drop 4).reverse) backward
    (fun g hg => back g (List.mem_reverse.mp hg)) (by simp; omega)
  have cut : step (step initial (l.take 4)) (l.drop 4) = matrix := by
    rw [← masks,step,step,step,← List.foldl_append,List.take_append_drop]
  rw [← cut,BorrowedExample.FiveCost.undo back,yes] at no
  contradiction

end Q1Grover.Borrowed.Sharp
