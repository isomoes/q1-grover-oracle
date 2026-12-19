import Q1Grover.DirectSum.Pool
import Mathlib.Algebra.BigOperators.Fin

/-! Direct sums on a product of wire labels. The individual actions can
differ. Both resources are distributed by one and the same assignment. -/
namespace Q1Grover.Borrowed.DirectSum
open Ambient Combine

variable {I : Type} {k b g : Nat}

def batch (f : Fin k → State I → State I) (s : State (Fin k × I)) (x : Fin k × I) :=
  f x.1 (fun i => s (x.1,i)) x.2

theorem batch_core {f : Fin k → State I → State I} (cf : ∀ t, Core (f t)) :
    Core (batch f) := by
  rintro ⟨t,i⟩
  exact (cf t).not_fixed (e := fun j => (t,j)) (H := batch f)
    (fun _ _ h => (Prod.mk.inj h).2) (fun _ => rfl) i

private def headEquiv : I ⊕ (Fin k × I) ≃ (Fin (k+1) × I) where
  toFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
  invFun x := Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
  left_inv := by rintro (i|⟨i,j⟩) <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases <;> simp

variable [Fintype I]

theorem batch_succ {f : Fin (k+1) → State I → State I} (cf : ∀ t, Core (f t)) :
    FourCost (batch f) b g ↔
      ∃ x y m n, x+y ≤ b ∧ m+n ≤ g ∧ FourCost (f 0) x m ∧
        FourCost (batch (fun i : Fin k => f i.succ)) y n := by
  rw [← budget_iff (cf 0) (batch_core (fun i : Fin k => cf i.succ))]
  symm
  apply relabel_iff headEquiv
  intro s
  funext p
  cases p <;> rfl

theorem batch_empty (f : Fin 0 → State I → State I) (b g : Nat) :
    FourCost (batch f) b g := by
  refine ⟨.empty,.empty,.empty,.empty,fun s => ?_,?_⟩
  · simp only [run,Layer.empty_act]
    funext p
    rcases p with ⟨i,_⟩|j
    · exact Fin.elim0 i
    rfl
  simp [Layer.cost,Layer.edges,Layer.empty]

/-- A common pool of `b` wires and `g` gates suffices precisely when
each position of the family can receive a feasible share of each. -/
theorem batch_iff {f : Fin k → State I → State I} (cf : ∀ t, Core (f t)) :
    FourCost (batch f) b g ↔ ∃ x m : Fin k → Nat,
      (∑ t, x t) ≤ b ∧ (∑ t, m t) ≤ g ∧ ∀ t, FourCost (f t) (x t) (m t) := by
  induction k generalizing b g with
  | zero =>
    exact iff_of_true (batch_empty _ _ _) ⟨fun _ => 0,fun _ => 0,by simp,by simp,
      fun t => Fin.elim0 t⟩
  | succ k ih =>
    rw [batch_succ cf]
    constructor
    · rintro ⟨x,y,m,n,le,cap,first,rest⟩
      obtain ⟨w,c,wl,cl,h⟩ := (ih (fun i : Fin k => cf i.succ)).mp rest
      refine ⟨Fin.cases x w,Fin.cases m c,?_,?_,?_⟩
      · simpa [Fin.sum_univ_succ] using (Nat.add_le_add_left wl x).trans le
      · simpa [Fin.sum_univ_succ] using (Nat.add_le_add_left cl m).trans cap
      intro t
      cases t using Fin.cases with
      | zero => exact first
      | succ i => simpa using h i
    rintro ⟨x,m,le,cap,h⟩
    rw [Fin.sum_univ_succ] at le cap
    exact ⟨_,_,_,_,le,cap,h 0,(ih (fun i : Fin k => cf i.succ)).mpr
      ⟨fun i => x i.succ,fun i => m i.succ,le_rfl,le_rfl,fun i => h i.succ⟩⟩

abbrev copies (k : Nat) (F : State I → State I) := batch (fun _ : Fin k => F)

/-- Repeating an action with a single feasible corner scales both
thresholds. Zero copies need neither borrowed wires nor gates. -/
theorem rectangle {F : State I → State I} (cf : Core F) {w c : Nat}
    (rule : ∀ x m, FourCost F x m ↔ w ≤ x ∧ c ≤ m) (k b g : Nat) :
    FourCost (copies k F) b g ↔ k*w ≤ b ∧ k*c ≤ g := by
  induction k generalizing b g with
  | zero => exact iff_of_true (batch_empty _ _ _) (by simp)
  | succ k ih =>
    rw [copies,batch_succ (fun _ => cf),Nat.succ_mul,Nat.succ_mul]
    constructor
    · rintro ⟨x,y,m,n,le,cap,one,tail⟩
      have p := (rule x m).mp one
      have q := (ih y n).mp tail
      omega
    rintro ⟨le,cap⟩
    exact ⟨w,k*w,c,k*c,by omega,by omega,(rule _ _).mpr ⟨le_rfl,le_rfl⟩,
      (ih _ _).mpr ⟨le_rfl,le_rfl⟩⟩

/-- A first borrowed wire saving `s` gates and no subsequent savings
give an arbitrary staircase on copies. Avoid truncated subtraction by
specifying both linear inequalities. -/
theorem staircase {F : State I → State I} (cf : Core F) {c s : Nat}
    (rule : ∀ x m, FourCost F x m ↔ c ≤ m ∧ (x = 0 → c+s ≤ m)) (k b g : Nat) :
    FourCost (copies k F) b g ↔ k*c ≤ g ∧ k*(c+s) ≤ g + b*s := by
  induction k generalizing b g with
  | zero => exact iff_of_true (batch_empty _ _ _) (by simp)
  | succ k ih =>
    rw [copies,batch_succ (fun _ => cf),Nat.succ_mul,Nat.succ_mul]
    constructor
    · rintro ⟨x,y,m,n,le,cap,one,tail⟩
      obtain ⟨a,p⟩ := (rule x m).mp one
      have q := (ih y n).mp tail
      have paid : c+s ≤ m+x*s := by
        by_cases zero : x = 0
        · exact (p zero).trans (Nat.le_add_right _ _)
        have paid := Nat.mul_le_mul_right s (show 1 ≤ x by omega)
        rw [one_mul] at paid
        omega
      have sum := Nat.mul_le_mul_right s le
      rw [Nat.add_mul] at sum
      omega
    rintro ⟨le,cap⟩
    cases b with
    | zero =>
      rw [Nat.zero_mul] at cap
      have base : k*c ≤ k*(c+s) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact ⟨0,0,c+s,k*(c+s),le_rfl,by omega,(rule _ _).mpr (by omega),
        (ih _ _).mpr (by omega)⟩
    | succ b =>
      rw [Nat.succ_mul] at cap
      exact ⟨1,b,c,g-c,by omega,by omega,(rule _ _).mpr (by omega),
        (ih _ _).mpr (by omega)⟩

end Q1Grover.Borrowed.DirectSum
