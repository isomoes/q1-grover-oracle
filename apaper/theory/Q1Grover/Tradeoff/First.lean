import Q1Grover.Tradeoff.Curve
import Q1Grover.Tradeoff.Boundary8
import Q1Grover.Tradeoff.Boundary9
import Q1Grover.Tradeoff.Witness

/-! Sharp thresholds for a gate saving at a common four-layer deadline.
The narrower register must already support a four-layer implementation.
There is no restriction on how much additional workspace is offered. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient DirectSum

variable {n g : Nat} {F : State (Fin n) → State (Fin n)}

theorem Boundary8.curve :
    ∃ F, Table.Model F Boundary8.matrix Boundary8.dual ∧ Curve F 14 := by
  obtain ⟨F,m,a,b⟩ := Boundary8.witness
  exact ⟨F,m,of_optima (fun i h => m.nontrivial i h.1 h.2) a b
    (fun t => (by decide : ¬15 ≤ 14) (Boundary8.optimal m t)) (by decide) (by decide)⟩

theorem Boundary9.curve :
    ∃ F, Table.Model F Boundary9.matrix Boundary9.dual ∧ Curve F 15 := by
  obtain ⟨F,m,a,b⟩ := Boundary9.witness
  exact ⟨F,m,of_optima (fun i h => m.nontrivial i h.1 h.2) a b
    (fun t => (by decide : ¬16 ≤ 15) (Boundary9.optimal m t)) (by decide) (by decide)⟩

theorem Witness.toCurve {F : State (Fin 8) → State (Fin 8)} (h : Witness F) :
    Curve F 15 :=
  ⟨h.core,fun b => (h.depth b).2,h.curve⟩

/-- The possible separation budgets on exactly eight data positions. -/
theorem eight_iff (g : Nat) :
    (∃ F : State (Fin 8) → State (Fin 8), Gap F g) ↔ g = 14 ∨ g = 15 := by
  constructor
  · rintro ⟨_,h⟩
    exact h.eight.2
  rintro (rfl|rfl)
  · obtain ⟨F,_,h⟩ := Boundary8.curve
    exact ⟨F,h.gap⟩
  obtain ⟨F,h⟩ := witness
  exact ⟨F,h.gap⟩

/-- Every separation close to the first possible gate budget is already
between zero and one borrowed wire, and has no free identity coordinate. -/
theorem Gap.near (h : Gap F g) (le : 2*g < n+28) : Step F 1 g ∧ Core F := by
  obtain ⟨k,p⟩ := gap_iff.mp h
  have t := necessary p
  have eq : k = 1 := by
    unfold overhead at t
    split_ifs at t <;> omega
  subst k
  exact ⟨p,p.core le⟩

/-- Ceiling of (n+20)/2, used only on registers of size at least eight. -/
def firstCost (n : Nat) := (n+21)/2

theorem family (hn : 8 ≤ n) :
    ∃ F : State (Fin n) → State (Fin n), Curve F (firstCost n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 9
    · rcases (show n = 8 ∨ n = 9 by omega) with rfl|rfl
      · obtain ⟨F,_,c⟩ := Boundary8.curve
        exact ⟨F,c⟩
      obtain ⟨F,_,c⟩ := Boundary9.curve
      exact ⟨F,c⟩
    obtain ⟨_,c⟩ := ih (n-2) (by omega) (by omega)
    have p := c.pad
    rwa [show n-2+2 = n by omega,show firstCost (n-2)+1 = firstCost n by
      unfold firstCost; omega] at p

theorem sharp (hn : 8 ≤ n) :
    ∃ F : State (Fin n) → State (Fin n),
      (∀ b d, Minimum.Within F b d ↔ 4 ≤ d) ∧
      (∀ b g, FourCost F b g ↔ firstCost n ≤ g ∧ (b = 0 → firstCost n + 1 ≤ g)) ∧
      (∀ k b g, FourCost (copies k F) b g ↔ k*(firstCost n+1) - min k b ≤ g) ∧
      (∃ g, DataFiveCost F g ∧ g+3 ≤ firstCost n) := by
  obtain ⟨F,c⟩ := family hn
  exact ⟨F,c.exact,c.cost,c.copies_cost,c.five⟩

/-- The cap bounds the choice of separating budget, with no restriction
on either of the two widths. -/
theorem first (n cap : Nat) :
    (∃ (F : State (Fin n) → State (Fin n)) (g : Nat), g ≤ cap ∧ Gap F g) ↔
      8 ≤ n ∧ n + 20 ≤ 2*cap := by
  constructor
  · rintro ⟨_,_,le,h⟩
    have := h.lower
    omega
  rintro ⟨hn,le⟩
  obtain ⟨F,c⟩ := family hn
  exact ⟨F,firstCost n,by unfold firstCost; omega,c.gap⟩

/-- The minimum separating budget is itself attained, with a single
borrowed wire. The statement holds on each register, not just for n ≤ N. -/
theorem exact_minimum (n : Nat) :
    (∃ (F : State (Fin n) → State (Fin n)) (g : Nat), Gap F g) ↔ 8 ≤ n := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.lower.1
  intro hn
  obtain ⟨F,c⟩ := family hn
  exact ⟨F,firstCost n,c.gap⟩

theorem first_borrow (n b cap : Nat) :
    (∃ (F : State (Fin n) → State (Fin n)) (g : Nat),
      g ≤ cap ∧ Four F 0 ∧ FourCost F b g ∧ ¬FourCost F 0 g) ↔
      8 ≤ n ∧ 1 ≤ b ∧ n+20 ≤ 2*cap := by
  constructor
  · rintro ⟨F,g,le,plain,sol,no⟩
    have := (first n cap).mp ⟨F,g,le,0,b,plain,sol,no⟩
    have ne : b ≠ 0 := by rintro rfl; exact no sol
    omega
  rintro ⟨hn,pos,le⟩
  obtain ⟨F,c⟩ := family hn
  exact ⟨F,firstCost n,by unfold firstCost; omega,
    ((c.cost 0 (firstCost n + 1)).mpr (by omega)).four,
    (c.cost b _).mpr (by omega),fun t => Nat.not_succ_le_self _ (((c.cost 0 _).mp t).2 rfl)⟩

end Q1Grover.Borrowed.Tradeoff
