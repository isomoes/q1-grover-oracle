import Q1Grover.Penalty.Bound
import Q1Grover.DirectSum.Batch

/-! Both optima for the very same action, at every multiplicity. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open Ambient DirectSum

theorem core : Core target := by
  intro i h
  have t := h.1
  have changed : ∀ j : Fin 5, ∃ a b c d e : Bool,
      target (BorrowedExample.five a b c d e) j ≠ BorrowedExample.five a b c d e j := by
    decide +kernel
  obtain ⟨a,b,c,d,e,no⟩ := changed i
  exact no (t _)

theorem four_cost (k b g : Nat) :
    FourCost (goal (k := k)) b g ↔ k ≤ b ∧ 12*k ≤ g := by
  have eq := rectangle core borrowed_cost k b g
  rw [Nat.mul_one,Nat.mul_comm k 12] at eq
  exact eq

theorem four_width (k b : Nat) : Four (goal (k := k)) b ↔ k ≤ b := by
  constructor
  · rintro ⟨L,U,V,R,h⟩
    exact ((four_cost k b _).mp ⟨L,U,V,R,h,le_rfl⟩).1
  exact fun le => ((four_cost k b _).mpr ⟨le,le_rfl⟩).four

def fiveBudget (k b g : Nat) :=
  ∃ L U E V R : Layer (Wires k ⊕ Fin b),
    (∀ s, eval [L,U,E,V,R] s = Sum.elim (goal (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
    L.cost + U.cost + E.cost + V.cost + R.cost ≤ g

theorem five_budget (k b g : Nat) : fiveBudget k b g ↔ 9*k ≤ g := by
  let f := fun (i : Fin k) (j : Fin 5) => (Sum.inl (i,j) : Wires k ⊕ Fin b)
  have d : Copies.DisjointCopies f :=
    fun _ _ _ _ eq => Prod.mk.inj (Sum.inl.inj eq)
  rw [← ambient_cost d]
  constructor
  · rintro ⟨L,U,E,V,R,act,le⟩
    refine ⟨L,U,E,V,R,fun i => ⟨fun s => ?_,?_⟩,?_,le⟩
    · rw [act]; rfl
    · intro s hs
      rw [act]
      rintro (⟨j,a⟩|t) out
      · have z : s ∘ f j = fun _ => false := by
          funext u
          apply hs
          rintro ⟨r,h⟩
          obtain rfl := (d h).1
          exact out ⟨a,rfl⟩
        change target (s ∘ f j) a = false
        rw [z]
        fin_cases a <;> rfl
      exact hs _ out
    intro s w out
    rw [act]
    rcases w with ⟨i,j⟩|t
    · exact (out ⟨i,j,rfl⟩).elim
    rfl
  rintro ⟨L,U,E,V,R,act,off,le⟩
  refine ⟨L,U,E,V,R,fun s => ?_,le⟩
  funext w
  rcases w with ⟨i,j⟩|t
  · exact congrFun ((act i).1 s) j
  exact off s _ (fun ⟨_,_,h⟩ => nomatch h)

/-- The three-gate saving per necessary wire is sharp for every `k`,
even against an arbitrary supply of wires at the longer deadline. -/
theorem sharp (k : Nat) :
    (∀ b, Four (goal (k := k)) b ↔ k ≤ b) ∧
    (∀ b g, FourCost (goal (k := k)) b g ↔ k ≤ b ∧ 12*k ≤ g) ∧
    (∀ b g, fiveBudget k b g ↔ 9*k ≤ g) :=
  ⟨four_width k,four_cost k,five_budget k⟩

end Q1Grover.Borrowed.Sharp.Penalty
