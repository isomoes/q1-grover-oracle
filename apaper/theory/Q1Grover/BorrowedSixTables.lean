import Q1Grover.BorrowedBridge

/-! Small synthesis certificate for the six-wire obstruction. The first
relay is A; if both are B the caller first reverses time. Coordinates 0,1
are the active endpoints in U, 2,3 in V, and 4,5 the U partners. -/
namespace Q1Grover.Borrowed.Width.Six
open BorrowedExample (Matching Rows Bits step column column_run)

abbrev I := Fin 6
abbrev Gate := I × I
abbrev Table := BorrowedExample.Layer 6
abbrev Side := Fin 3 × Bool × Bool

def dir (r : Bool) (a b : I) : Gate := if r then (b,a) else (a,b)

/-- Diagonal, crossed, or within-group pairs, then one bit per direction. -/
def outer (a b c d : I) (s : Side) : Table :=
  match s.1.val with
  | 0 => [dir s.2.1 a c,dir s.2.2 b d]
  | 1 => [dir s.2.1 a d,dir s.2.2 b c]
  | _ => [dir s.2.1 a b,dir s.2.2 c d]

def left (s : Side) := outer 2 3 4 5 s
def right (s : Side) := outer 0 1 4 5 s
def front (b : Bool) : Table := [(0,4),dir b 1 5]
def extra (b : Bool) : Table := [(0,2),dir b 1 3]
def back (b swap : Bool) : Table :=
  if swap then [(5,2),dir b 4 3] else [(4,2),dir b 5 3]

structure Four where
  l : Table
  u : Table
  v : Table
  r : Table

def Four.layers (t : Four) := [t.l,t.u,t.v,t.r]

/-- The same-type two-cycle. These are the local replacements in sections
2 and 3 of borrowed-six.md. The kernel checks all 12 × 12 choices below. -/
def cycle (l r : Side) : Four :=
  let a := l.2.1
  let b := l.2.2
  let c := r.2.1
  let d := r.2.2
  let P := dir b 4 5
  let Q := dir d 4 5
  let X := dir c 0 1
  let Y := dir a 2 3
  let U := front false
  let V := back false true
  let E := extra false
  if l.1 == 0 then
    ⟨[(0,if a then 4 else 2),(1,if b then 5 else 3)],left l,V,right r⟩
  else if l.1 == 1 && a then
    ⟨[dir b 3 4,(0,2),(1,5)],[(0,4),(1,3)],[(4,3),(1,2)],right r⟩
  else if l.1 == 1 && b then
    ⟨[dir a 2 5,(1,3),(0,4)],[(1,5),(0,2)],[(5,2),(0,3)],right r⟩
  else if r.1 == 1 then
    ⟨left l,U,right r,[(if c then 0 else 5,2),(if d then 1 else 4,3)]⟩
  else if r.1 == 0 && !c then
    ⟨left l,[(1,5),(0,3)],[(5,2),(1,3)],[dir d 1 5,(0,2),(4,3)]⟩
  else if r.1 == 0 && !d then
    ⟨left l,[(0,4),(1,2)],[(4,3),(0,2)],[dir c 0 4,(1,3),(5,2)]⟩
  else if l.1 == 2 && r.1 == 2 then
    ⟨[P,(if a then 0 else 1,if c then 2 else 3)],Y::U,X::V,[Q,if a then (1,3) else (0,2)]⟩
  else if r.1 == 2 then
    ⟨if c then [(0,4),(1,2)] else [(1,5),(0,3)],left l,X::V,Q::E⟩
  else if l.1 == 2 then
    ⟨P::E,Y::U,right r,if a then [(4,3),(1,2)] else [(5,2),(0,3)]⟩
  else
    ⟨[(0,3),(2,5)],[(0,2),(3,4),(1,5)],[(4,0),(5,2),(1,3)],[(0,3),(5,1)]⟩

def solution (b swap : Bool) (l r : Side) : Four :=
  if !swap then ⟨left l,back b false,front b,right r⟩
  else if b then ⟨left l,[(0,4),(5,2),(3,1)],[(0,2),(5,1),(3,4)],right r⟩
  else cycle l r

def original (b swap : Bool) (l r : Side) : List Table :=
  [left l,front b,extra b,back b swap,right r]

/-- Bit j is the value of this wire on input j, for all 64 assignments. -/
def inputs (i : I) : Nat :=
  match i.val with
  | 0 => 0xAAAAAAAAAAAAAAAA
  | 1 => 0xCCCCCCCCCCCCCCCC
  | 2 => 0xF0F0F0F0F0F0F0F0
  | 3 => 0xFF00FF00FF00FF00
  | 4 => 0xFFFF0000FFFF0000
  | _ => 0xFFFFFFFF00000000

theorem inputs_surj (s : Bits 6) : ∃ j, column inputs j = s := by
  let index := fun a b c d e f : Bool =>
    a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat
  have test : ∀ a b c d e f : Bool, ∀ i : I,
      column inputs (index a b c d e f) i =
        (match i.val with
         | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) := by
    unfold index
    decide +kernel
  refine ⟨index (s 0) (s 1) (s 2) (s 3) (s 4) (s 5),?_⟩
  funext i
  rw [test]
  fin_cases i <;> rfl

def Check (b swap : Bool) (l r : Side) (t : Four) : Prop :=
  Matching t.l ∧ Matching t.u ∧ Matching t.v ∧ Matching t.r ∧
  ∀ i : I, (t.layers.foldl step inputs) i = ((original b swap l r).foldl step inputs) i

instance (b swap : Bool) (l r : Side) (t : Four) : Decidable (Check b swap l r t) := by
  unfold Check
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem verified : ∀ b swap l r, Check b swap l r (solution b swap l r) := by
  decide +kernel

theorem synthesis (b swap : Bool) (l r : Side) :
    ∃ t : Four, Matching t.l ∧ Matching t.u ∧ Matching t.v ∧ Matching t.r ∧
      ∀ s, BorrowedExample.run s t.layers = BorrowedExample.run s (original b swap l r) := by
  obtain ⟨hl,hu,hv,hr,eq⟩ := verified b swap l r
  refine ⟨_,hl,hu,hv,hr,?_⟩
  intro s
  obtain ⟨j,rfl⟩ := inputs_surj s
  rw [← column_run,← column_run,funext eq]

end Q1Grover.Borrowed.Width.Six
