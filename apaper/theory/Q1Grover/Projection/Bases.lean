import Q1Grover.Projection.Sum
import Q1Grover.Tradeoff.Boundary8
import Q1Grover.Tradeoff.Boundary9

/-! Small, directly checkable projected row certificates. The 8 and 9
wire examples use just three and four selected columns, respectively. -/
namespace Q1Grover.Borrowed.Projection
open Tradeoff

variable {n g r : Nat} {F : State (Fin n) → State (Fin n)} {m h : Fin n → Nat}

def word (w : Nat) : State (Fin n) := fun i => w.testBit i.val

def basis (i : Fin n) : State (Fin n) := fun j => decide (j = i)

theorem from_model (model : Table.Model F m h)
    {p : State (Fin n)} {a : Fin g → Fin n} {z : Fin r → State (Fin n)}
    (check : Certificate basis (word ∘ h) p a z) : Bound F (g+r) := by
  obtain ⟨G,inv,zero,bits⟩ := model.inv
  have eq : G ∘ pulse = word ∘ h := by
    funext j i
    simpa [Table.coordinate,Cut.bits,word] using bits i.val j
  have start : (pulse (W := Fin n)) = basis := by
    funext i j; simp [pulse,basis]
  refine ⟨G,inv,zero,Fin g,Fin r,inferInstance,inferInstance,p,a,z,?_,by simp⟩
  rw [eq,start]
  exact check

private theorem small : Certificate (basis (n := 8)) (word ∘ Boundary8.dual)
    (word 14) id (word ∘ Probe.rows (n := 3) [6,10,12]) := by
  constructor
  · exact Function.injective_id
  · decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem large : Certificate (basis (n := 9)) (word ∘ Boundary9.dual)
    (word 270) (Fin.castLE (by decide : 8 ≤ 9)) (word ∘ Probe.rows (n := 4) [6,10,12,260]) := by
  constructor
  · intro i j e; exact Fin.ext (congrArg (fun x : Fin 9 => x.val) e)
  · decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem eight {F : State (Fin 8) → State (Fin 8)}
    (model : Table.Model F Boundary8.matrix Boundary8.dual) : Bound F 11 :=
  from_model model small

theorem nine {F : State (Fin 9) → State (Fin 9)}
    (model : Table.Model F Boundary9.matrix Boundary9.dual) : Bound F 12 :=
  from_model model large

end Q1Grover.Borrowed.Projection
