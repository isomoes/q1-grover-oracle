import Q1Grover.Penalty.Timing
import Q1Grover.BorrowedCopies
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact accounting over all blocks, including gates between copies. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open BorrowedExample (dataWires)
open Q1Grover.Borrowed.Copies (DisjointCopies parallel parallel_cost local_act)
noncomputable section

abbrev Wires (k : Nat) := Fin k × Fin 5
variable {k : Nat}

def block (i : Fin k) (j : Fin 5) : Wires k := (i,j)
def goal (s : State (Wires k)) (p : Wires k) := target (s ∘ block p.1) p.2

theorem disjoint : DisjointCopies (block (k := k)) :=
  fun _ _ _ _ h => Prod.mk.inj h

theorem diagonal {t : List (Layer (Wires k))} (h : ∀ s, eval t s = goal s) (i : Fin k) :
    Diagonal (block i) t := by
  constructor
  · intro s
    rw [h]
    rfl
  intro s hs
  rw [h]
  rintro ⟨j,a⟩ outside
  have z : s ∘ block j = fun _ => false := by
    funext b
    apply hs
    rintro ⟨r,e⟩
    obtain rfl := (disjoint e).1
    exact outside ⟨a,rfl⟩
  change target (s ∘ block j) a = false
  rw [z]
  fin_cases a <;> rfl

theorem charge_sum (t : List (Layer (Wires k))) :
    ∑ i : Fin k, charge (dataWires (block i)) t = 2 * (t.map Layer.cost).sum := by
  classical
  induction t with
  | nil => simp [charge]
  | cons A t ih =>
    have count (f : Wires k × Wires k → Wires k) :
        ∑ i : Fin k, (A.edges.filter fun p => dataWires (block i) (f p)).card = A.cost := by
      have eq (i : Fin k) (w : Wires k) : dataWires (block i) w ↔ w.1 = i := by
        rcases w with ⟨j,b⟩
        simp [dataWires,block,eq_comm]
      simp only [eq]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun p => (f p).1)
        (s := A.edges) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have add (i : Fin k) : charge (dataWires (block i)) (A :: t) =
        endpoints (dataWires (block i)) A + charge (dataWires (block i)) t := rfl
    simp only [add,Finset.sum_add_distrib,ih,endpoints,List.map_cons,List.sum_cons]
    rw [count Prod.fst,count Prod.snd]
    omega

variable {L U E V R : Layer (Wires k)}

/-- A local estimate may be summed without excluding any cross-copy gates. -/
theorem sum_lower
    (bound : ∀ i : Fin k, 18 ≤ charge (dataWires (block i)) [L,U,E,V,R]) :
    9*k ≤ L.cost + U.cost + E.cost + V.cost + R.cost := by
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [charge_sum] at le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at le
  change k * 18 ≤ _ at le
  omega

theorem sparse_lower (h : ∀ s, eval [L,U,E,V,R] s = goal s)
    (few : ∀ i : Fin k, Sparse (block i) [L,U,E,V,R]) :
    9*k ≤ L.cost + U.cost + E.cost + V.cost + R.cost := by
  apply sum_lower
  intro i
  have b := sparse_bound (fun _ _ eq => (disjoint eq).2) (diagonal h i) (few i)
  exact (Nat.le_add_right _ _).trans b

theorem three_lower (h : ∀ s, eval [L,U,E,V,R] s = goal s)
    (few : ∀ i : Fin k, cross (dataWires (block i)) [L,U,E,V,R] ≤ 3) :
    9*k ≤ L.cost + U.cost + E.cost + V.cost + R.cost :=
  sparse_lower h (fun i => sparse_of_three (few i))

theorem timed_lower (h : ∀ s, eval [L,U,E,V,R] s = goal s)
    (few : ∀ i : Fin k, ¬Sandwich (dataWires (block i)) [L,U,E,V,R] ∨
      ¬Sandwich (dataWires (block i)) (transpose [L,U,E,V,R])) :
    9*k ≤ L.cost + U.cost + E.cost + V.cost + R.cost := by
  apply sum_lower
  intro i
  exact (Nat.le_add_right _ _).trans
    (timed_bound (fun _ _ eq => (disjoint eq).2) (diagonal h i) (few i))

theorem upper (k : Nat) :
    ∃ L U E V R : Layer (Wires k), (∀ s, eval [L,U,E,V,R] s = goal s) ∧
      L.cost + U.cost + E.cost + V.cost + R.cost = 9*k ∧
      ∀ i : Fin k, Sparse (block i) [L,U,E,V,R] := by
  obtain ⟨A,B,C,D,F,eq,b⟩ := (data_cost 9).mpr le_rfl
  have exactCost := Nat.le_antisymm b (data_lower A B C D F eq)
  have d := disjoint (k := k)
  refine ⟨parallel d A,parallel d B,parallel d C,parallel d D,parallel d F,?_,?_,?_⟩
  · intro s
    funext ⟨i,j⟩
    have localEq : eval [parallel d A,parallel d B,parallel d C,parallel d D,parallel d F] s
        ∘ block i = target (s ∘ block i) := by
      simp only [eval,local_act,eq]
    exact congrFun localEq j
  · simp only [parallel_cost,← Nat.mul_add,exactCost,Nat.mul_comm k 9]
  intro i
  have closed (X : Layer (Fin 5)) : Closed (dataWires (block i)) (parallel d X) := by
    rintro _ _ ⟨j,a,b,_,rfl,rfl⟩ ⟨c,h⟩
    obtain rfl := (disjoint h).1
    exact ⟨b,rfl⟩
  exact .inl (by simp [rounds,closed])

end
end Q1Grover.Borrowed.Sharp.Penalty
