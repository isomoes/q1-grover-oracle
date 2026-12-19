import Q1Grover.BorrowedNineModel

/-! Explicit inverse and row identities for the nine-wire block. -/

namespace Q1Grover.Borrowed.Nine

open Cut (bits)
open Table (basis coordinate)

def unpack (s : State I) : State I :=
  nine (s 0 ^^ s 6) (s 1 ^^ s 7) (s 2 ^^ s 8)
    (s 0 ^^ s 3 ^^ s 6 ^^ s 8) (s 1 ^^ s 4 ^^ s 6 ^^ s 7)
    (s 2 ^^ s 5 ^^ s 7 ^^ s 8) (s 0 ^^ s 2 ^^ s 5 ^^ s 7 ^^ s 8)
    (s 0 ^^ s 1 ^^ s 3 ^^ s 6 ^^ s 8) (s 1 ^^ s 2 ^^ s 4 ^^ s 6 ^^ s 7)

theorem unpack_target (s : State I) : unpack (target s) = s := by
  have cancel : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := by decide
  funext i
  fin_cases i <;> simp [unpack, target, nine, Bool.xor_left_comm,
    Bool.xor_comm, cancel]

theorem matrix_bits (k : Nat) : bits matrix k = target (bits basis k) := by
  let b := basis (n := 9)
  have eq : matrix = nine (b 5 ^^^ b 6) (b 3 ^^^ b 7)
      (b 4 ^^^ b 8) (b 0 ^^^ b 2 ^^^ b 3 ^^^ b 4 ^^^ b 8)
      (b 0 ^^^ b 1 ^^^ b 4 ^^^ b 5 ^^^ b 6)
      (b 1 ^^^ b 2 ^^^ b 3 ^^^ b 5 ^^^ b 7)
      (b 0 ^^^ b 5 ^^^ b 6) (b 1 ^^^ b 3 ^^^ b 7)
      (b 2 ^^^ b 4 ^^^ b 8) := by
    funext i
    fin_cases i <;> decide +kernel
  rw [eq]
  funext i
  fin_cases i <;> simp [bits, target, nine, Nat.testBit_xor, b]

theorem inverse_bits (k : Nat) (j : I) :
    coordinate id k (unpack (pulse j)) = bits inverseTranspose k j := by
  by_cases hk : k < 9
  · have test : ∀ i j : I, unpack (fun a => decide (a = j)) i =
        (inverseTranspose j).testBit i.val := by decide +kernel
    rw [coordinate, dif_pos hk, show pulse j = fun a => decide (a = j) by
      funext a; simp [pulse]]
    exact test ⟨k,hk⟩ j
  rw [coordinate, dif_neg hk]
  have bound : ∀ i : I, inverseTranspose i < 2 ^ 9 := by decide
  exact (Nat.testBit_lt_two_pow ((bound j).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))).symm

theorem model : Table.Model target matrix inverseTranspose := by
  refine ⟨?_,?_,matrix_bits,unpack,unpack_target,?_,inverse_bits⟩
  · funext i; fin_cases i <;> rfl
  · intro i row _
    have changed : ∀ j : I, matrix j ≠ basis j := by decide +kernel
    apply changed i
    apply Nat.eq_of_testBit_eq
    intro k
    exact (congrFun (matrix_bits k) i).trans (row _)
  · funext i; fin_cases i <;> rfl

end Q1Grover.Borrowed.Nine
