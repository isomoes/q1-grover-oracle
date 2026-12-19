import Q1Grover.Minimum.CoverBase
import Q1Grover.Minimum.Symmetry

/-! Soundness for arbitrary width and arbitrary lists of witnesses.

`pack` places the first row in the most significant digit. `power_rows`
recovers a constraint on every digit from one bit of a Cartesian power.
For each nonzero input the constraint is that the row has zero dot product
with that input. `nonsingular` therefore rules out the entire singular
part of the bit set at once.

On the circuit side, `column_run` computes the images of the basis states.
`apply_dot` extends these images to arbitrary inputs, so `mark_sound` gives
equality of functions, including for the empty set of wires.
-/
namespace Q1Grover.Borrowed.Minimum.Cert

open BorrowedExample (Rows step cx column)
variable {n : Nat} {m : Rows n}

def Bounded (m : Rows n) := ∀ i, m i < 2^n

theorem pack_lt (h : Bounded m) (l : List (Fin n)) : pack m l < (2^n)^l.length := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack, List.length_cons, Nat.pow_succ']
    exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega)
      (Nat.mul_le_mul_right _ (h i))

theorem digit {a b k x y : Nat} (hx : x < k) (hy : y < k)
    (e : a*k + x = b*k + y) : a = b ∧ x = y := by
  have ha : (a*k+x)/k = a := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hb : (b*k+y)/k = b := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  rw [e, hb] at ha
  subst b
  exact ⟨rfl, by omega⟩

theorem unpack {u : Rows n} (hm : Bounded m) (hu : Bounded u) (l : List (Fin n))
    (e : pack m l = pack u l) : ∀ i ∈ l, m i = u i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pack, pack] at e
    obtain ⟨h, t⟩ := digit (pack_lt hm l) (pack_lt hu l) e
    exact List.forall_mem_cons.mpr ⟨h, ih t⟩

theorem power_sound {s : List Nat} {b k z : Nat} (hs : ∀ a ∈ s, a < b)
    (h : (power b s k).testBit z) : z < b^k ∧
      (∀ i, k = i+1 → ∃ a ∈ s, ∃ t, (power b s i).testBit t ∧ z = a*b^i + t) := by
  induction k generalizing z with
  | zero =>
    change (2^0 : Nat).testBit z = true at h
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h
    simp [← h]
  | succ k ih =>
    rw [power] at h
    obtain ⟨a,ha,hit⟩ := get h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
    have lt := (ih hit.2).1
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Nat.pow_succ']
      exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega)
        (Nat.mul_le_mul_right _ (hs a ha))
    · cases hi
      exact ⟨a,ha,_,hit.2,by omega⟩

theorem power_rows {s : List Nat} (hs : ∀ a ∈ s, a < 2^n) (hm : Bounded m)
    (l : List (Fin n)) (h : (power (2^n) s l.length).testBit (pack m l)) :
    ∀ i ∈ l, m i ∈ s := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,ha,t,ht,e⟩ := (power_sound hs h).2 l.length rfl
    rw [pack] at e
    obtain ⟨rfl,rfl⟩ := digit (pack_lt hm l) (power_sound hs ht).1 e
    exact List.forall_mem_cons.mpr ⟨ha, ih ht⟩

theorem encode (x : State (Fin n)) :
    ∃ a : Nat, a < 2^n ∧ ∀ i : Fin n, a.testBit i.val = x i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,e⟩ := ih (fun i => x i.succ)
    refine ⟨Nat.bit (x 0) a, ?_, ?_⟩
    · rw [Nat.bit_val, Nat.pow_succ']
      have := Bool.toNat_le (x 0)
      omega
    · intro i
      cases i using Fin.cases with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ i =>
        rw [Fin.val_succ, Nat.testBit_add_one, Nat.bit_div_two]
        exact e i

abbrev Map (n : Nat) := State (Fin n) → State (Fin n)
def Linear (F : Map n) := ∀ x y, F (addBits x y) = addBits (F x) (F y)
def Represents (m : Rows n) (F : Map n) :=
  ∀ j : Fin n, column m j.val = F (column (unitRows n) j.val)

theorem matrix (F : Map n) : ∃ m, Bounded m ∧ Represents m F := by
  choose m h e using fun i : Fin n =>
    encode (fun j : Fin n => F (column (unitRows n) j.val) i)
  exact ⟨m,h,fun j => funext fun i => e i j⟩

def sumBits (a : Nat) (l : List (Fin n)) : State (Fin n) :=
  l.foldr (fun j x => if a.testBit j.val then
    addBits (column (unitRows n) j.val) x else x) (fun _ => false)

theorem sum_eq (a : Nat) (l : List (Fin n)) (hl : l.Nodup) (i : Fin n) :
    sumBits a l i = (decide (i ∈ l) && a.testBit i.val) := by
  induction l with
  | nil => simp [sumBits]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    change (if a.testBit j.val then addBits (column (unitRows n) j.val) (sumBits a l)
      else sumBits a l) i = _
    by_cases e : i = j
    · subst i
      cases h : a.testBit j.val <;>
        simp [addBits, column, unitRows, ih hl, hj, h]
    · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
      cases h : a.testBit j.val <;>
        simp [addBits, column, unitRows, ih hl, ne, e]

variable {F : Map n}

theorem zero_eq (lin : Linear F) : F (fun _ => false) = fun _ => false := by
  have h := lin (fun _ => false) (fun _ => false)
  funext i
  exact (congrFun h i).trans (by simp [addBits])

theorem apply_dot (lin : Linear F) (rep : Represents m F) (a : Nat) (i : Fin n) :
    F (fun j => a.testBit j.val) i = dot n (m i) a := by
  have eq : (fun j : Fin n => a.testBit j.val) = sumBits a (List.finRange n) := by
    funext j
    rw [sum_eq a _ (List.nodup_finRange n)]
    simp
  rw [eq, dot]
  induction List.finRange n with
  | nil => exact congrFun (zero_eq lin) i
  | cons j l ih =>
    unfold sumBits at *
    rw [List.foldr_cons, List.foldr_cons]
    cases h : a.testBit j.val with
    | false => simp [ih]
    | true =>
      simp only [if_true, lin _ _, addBits, ← rep j, ih, Bool.and_true]
      rfl

theorem nonsingular (hm : Bounded m) (lin : Linear F) (rep : Represents m F)
    (inj : Function.Injective F) :
    (singular n).testBit (pack m (List.finRange n)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,hx,h⟩ := get h
  simp only [List.mem_filter, List.mem_range, bne_iff_ne] at hx
  have all := power_rows (s := (List.range (2^n)).filter (fun a => !dot n a x))
    (fun _ ha => List.mem_range.mp (List.mem_of_mem_filter ha))
    hm (List.finRange n) (by simpa using h)
  have e : (fun j : Fin n => x.testBit j.val) = (fun _ => false) := by
    apply inj
    rw [zero_eq lin]
    funext i
    rw [apply_dot lin rep]
    simpa using (List.mem_filter.mp (all i (List.mem_finRange i))).2
  apply hx.2
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < n
  · exact congrFun e ⟨j,hj⟩
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx.1
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem run_bounded (w : Word n) : Bounded (w.foldl step (unitRows n)) := by
  have layer (l : BorrowedExample.Layer n) (u : Rows n) (h : Bounded u) :
      Bounded (step u l) := by
    induction l generalizing u with
    | nil => exact h
    | cons g l ih =>
      apply ih (cx u g)
      intro i
      unfold cx
      split
      · exact Nat.xor_lt_two_pow (h _) (h _)
      · exact h i
  have aux (u : Rows n) (h : Bounded u) : Bounded (w.foldl step u) := by
    induction w generalizing u with
    | nil => exact h
    | cons l w ih => exact ih _ (layer l u h)
  exact aux _ (fun i => Nat.pow_lt_pow_right (by decide) i.isLt)

theorem eval_linear (w : Word n) : Linear (eval w) := by
  have layer (l : BorrowedExample.Layer n) : Linear (fun x => BorrowedExample.stepBit x l) := by
    induction l with
    | nil => intro x y; rfl
    | cons g l ih =>
      intro x y
      have e : BorrowedExample.stepBit (addBits x y) [g] =
          addBits (BorrowedExample.stepBit x [g]) (BorrowedExample.stepBit y [g]) := by
        funext i
        by_cases h : i = g.2 <;>
          simp [BorrowedExample.stepBit, addBits, h, Bool.xor_left_comm]
      change BorrowedExample.stepBit (BorrowedExample.stepBit (addBits x y) [g]) l = _
      rw [e]
      exact ih _ _
  induction w with
  | nil => intro x y; rfl
  | cons l w ih =>
    intro x y
    change eval w (BorrowedExample.stepBit (addBits x y) l) = _
    exact (congrArg (eval w) (layer l x y)).trans (ih _ _)

theorem mark_sound (hm : Bounded m) (lin : Linear F) (rep : Represents m F)
    {w : Word n} (h : (mark w).testBit (pack m (List.finRange n))) : eval w = F := by
  rw [mark, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
  have eq : w.foldl step (unitRows n) = m :=
    funext fun i => unpack (run_bounded w) hm _ h i (List.mem_finRange i)
  have rep' : Represents m (eval w) := by
    rw [← eq]
    exact fun j => BorrowedExample.column_run _ _ _
  funext x i
  obtain ⟨a,_,ha⟩ := encode x
  rw [← show (fun j : Fin n => a.testBit j.val) = x from funext ha,
    apply_dot lin rep, apply_dot (eval_linear w) rep']

theorem twist_small {w : Word n} (h : Small w) (p : Equiv.Perm (Fin n)) (r d : Bool) :
    Small (twist w p r d) := by
  refine ⟨twist_legal h.1 p r d,?_⟩
  cases r <;> simpa [twist] using h.2

variable {ps : List (Equiv.Perm (Fin n))}

theorem orbit_sound (hm : Bounded m) (lin : Linear F) (rep : Represents m F)
    {w : Word n} (h : (orbit ps w).testBit (pack m (List.finRange n))) :
    ∃ (p : Equiv.Perm (Fin n)) (r d : Bool), eval (twist w p r d) = F := by
  obtain ⟨p,_,hit⟩ := get h
  simp only [Nat.testBit_or, Bool.or_eq_true] at hit
  rcases hit with ((h|h)|h)|h
  · exact ⟨p,false,false,mark_sound hm lin rep h⟩
  · exact ⟨p,false,true,mark_sound hm lin rep h⟩
  · exact ⟨p,true,false,mark_sound hm lin rep h⟩
  · exact ⟨p,true,true,mark_sound hm lin rep h⟩

/-- Completeness is checked by one equality of bit sets. The proof requires
no cardinality formula for GL and no completeness theorem for `ps`. -/
theorem sound {cs : List (Chunk ps)} (check : total ps cs = full n)
    (lin : Linear F) (inj : Function.Injective F) : Covered F := by
  obtain ⟨m,hm,rep⟩ := matrix F
  have h : (total ps cs).testBit (pack m (List.finRange n)) := by
    rw [check, full, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simpa using pack_lt hm (List.finRange n)
  rw [total, Nat.testBit_or, nonsingular hm lin rep inj, Bool.false_or] at h
  obtain ⟨c,_,hit⟩ := get h
  rcases c.valid with ⟨ws,e⟩ | ⟨w,hw,e⟩
  · rw [← e] at hit
    obtain ⟨w,_,hw⟩ := get hit
    split at hw
    · rename_i small
      obtain ⟨p,r,d,eq⟩ := orbit_sound hm lin rep hw
      have legal := twist_small small p r d
      exact Or.inl ⟨_,legal.1,legal.2,eq⟩
    · simp at hw
  · rw [← e] at hit
    exact Or.inr ⟨w,hw,orbit_sound hm lin rep hit⟩

end Q1Grover.Borrowed.Minimum.Cert
