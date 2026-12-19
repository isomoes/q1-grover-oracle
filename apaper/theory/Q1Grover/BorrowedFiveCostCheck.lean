import Q1Grover.BorrowedExample

/-! Separate the radius-four ball about the identity from the radius-three
ball about the target. Each step is one directed CNOT, with no depth limit. -/
namespace Q1Grover.BorrowedExample.FiveCost

abbrev Pred5 := Nat → Nat → Nat → Nat → Nat → Bool

/-- A separating decision tree. Only its values on the two balls matter. -/
def test (a b c d e : Nat) : Bool :=
  d != 23 &&
  (if a == 22 then d == 8
   else if b == 5 then d == 8 || e == 16
   else b != 29 &&
     (if a == 14 then e == 16
      else c != 6 || e != 24 || d == 8 ||
        (if b == 2 then a != 16 && (d != 17 || a != 7)
         else a == 1 && d != 15 && d != 17 && d != 22 &&
           (if d == 18 then b == 26
            else b != 19 && d != 5 && d != 19 && d != 20))))

/-- Pass the five masks directly to avoid reducing a chain of indexed
updates for every query in the tree. Each line fixes the target row. -/
def expand (p : Pred5) (a b c d e : Nat) : Bool :=
  p (a ^^^ b) b c d e && p (a ^^^ c) b c d e && p (a ^^^ d) b c d e && p (a ^^^ e) b c d e &&
  p a (b ^^^ a) c d e && p a (b ^^^ c) c d e && p a (b ^^^ d) c d e && p a (b ^^^ e) c d e &&
  p a b (c ^^^ a) d e && p a b (c ^^^ b) d e && p a b (c ^^^ d) d e && p a b (c ^^^ e) d e &&
  p a b c (d ^^^ a) e && p a b c (d ^^^ b) e && p a b c (d ^^^ c) e && p a b c (d ^^^ e) e &&
  p a b c d (e ^^^ a) && p a b c d (e ^^^ b) && p a b c d (e ^^^ c) && p a b c d (e ^^^ d)

def eval (p : Pred5) (x : Rows 5) := p (x 0) (x 1) (x 2) (x 3) (x 4)

theorem expand_sound {p : Pred5} {x : Rows 5} (h : eval (expand p) x = true)
    (g : Fin 5 × Fin 5) (ne : g.1 ≠ g.2) : eval p (cx x g) = true := by
  simp only [eval,expand,Bool.and_eq_true,and_assoc] at h
  obtain ⟨a,b,c,d,e,f,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := h
  obtain ⟨i,j⟩ := g
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption

def fast (side : Bool) : Nat → Pred5
  | 0 => fun a b c d e => test a b c d e == side
  | n+1 => fun a b c d e => test a b c d e == side && expand (fast side n) a b c d e

def near := eval test
def checkBall (b : Bool) (n : Nat) := eval (fast b n)

set_option maxHeartbeats 8000000

theorem from_id : checkBall true 4 initial = true := by decide +kernel
theorem from_target : checkBall false 3 matrix = true := by decide +kernel

end Q1Grover.BorrowedExample.FiveCost
