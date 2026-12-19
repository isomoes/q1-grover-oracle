import Q1Grover.BorrowedProbeModel

/-! A nine-wire block with three cyclically coupled relays. A port records
only the gates internal to the block. A free port may meet an outside wire.
Both halves of a four-layer implementation have the same midpoint rows in
the primal and inverse transpose. -/

namespace Q1Grover.Borrowed.Nine

abbrev I := Fin 9
abbrev J := Fin 3
open Probe

def x (i : J) : I := ⟨i.val, by omega⟩
def y (i : J) : I := ⟨i.val + 3, by omega⟩
def p (i : J) : I := ⟨i.val + 6, by omega⟩
def prevY (i : J) : I := y (i + 2)
def nextY (i : J) : I := y (i + 1)

def nine {α : Type} (a b c d e f g h i : α) (j : I) : α :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i

def matrix : I → Nat := nine 96 136 272 285 115 174 97 138 276
def inverseTranspose : I → Nat := nine 201 402 356 136 272 96 409 370 236
def board : Board 9 := finish matrix inverseTranspose

def target (s : State I) : State I :=
  nine (s 5 ^^ s 6) (s 3 ^^ s 7) (s 4 ^^ s 8)
    (s 0 ^^ s 2 ^^ s 3 ^^ s 4 ^^ s 8) (s 0 ^^ s 1 ^^ s 4 ^^ s 5 ^^ s 6)
    (s 1 ^^ s 2 ^^ s 3 ^^ s 5 ^^ s 7) (s 0 ^^ s 5 ^^ s 6)
    (s 1 ^^ s 3 ^^ s 7) (s 2 ^^ s 4 ^^ s 8)

variable {W : Type}

structure Required (e : I → W) (L U V R : Layer W) : Prop where
  left : ∀ i, L.gate (e (prevY i)) (e (p i))
  front : ∀ i, U.gate (e (x i)) (e (p i))
  back : ∀ i, V.gate (e (p i)) (e (nextY i))
  right : ∀ i, R.gate (e (p i)) (e (x i))
  forward : ∀ i, Pass e L U (x i) (y i)
  reverse : ∀ i, Pass e V R (x i) (y i)

end Q1Grover.Borrowed.Nine
