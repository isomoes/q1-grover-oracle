import Q1Grover.Penalty.Copies

/-! Gate accounting for disjoint five-wire copies embedded in a larger set.
Every endpoint off the union is charged separately. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open BorrowedExample (dataWires five as_relation)
open Q1Grover.Borrowed.Copies (DisjointCopies parallel parallel_cost local_act off_act)
noncomputable section

variable {k : Nat} {W : Type} [Fintype W] {e : Fin k → Fin 5 → W}

def outside (e : Fin k → Fin 5 → W) (w : W) := ¬∃ i, dataWires (e i) w

theorem ambient_sum (d : DisjointCopies e) (t : List (Layer W)) :
    (∑ i : Fin k, charge (dataWires (e i)) t) + charge (outside e) t =
      2 * (t.map Layer.cost).sum := by
  classical
  induction t with
  | nil => simp [charge]
  | cons A t ih =>
    have count (f : W × W → W) :
        (∑ i : Fin k, (A.edges.filter fun p => dataWires (e i) (f p)).card) +
          (A.edges.filter fun p => outside e (f p)).card = A.cost := by
      let B := fun i => A.edges.filter fun p => dataWires (e i) (f p)
      have dis : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := by
        intro i _ j _ ne
        apply Finset.disjoint_left.mpr
        intro p hi hj
        obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hj).2
        exact ne (d (ha.trans hb.symm)).1
      have eq : Finset.univ.biUnion B = A.edges.filter (fun p => ∃ i, dataWires (e i) (f p)) := by
        ext p
        simp [B]
      rw [← Finset.card_biUnion dis,eq]
      unfold outside Layer.cost
      convert Finset.card_filter_add_card_filter_not (s := A.edges)
        (fun p => ∃ i, dataWires (e i) (f p)) using 1
      congr 3
    have add (D : W → Prop) : charge D (A :: t) = endpoints D A + charge D t := rfl
    have a := count Prod.fst
    have b := count Prod.snd
    simp only [add,endpoints,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    omega

theorem ambient_of_local (d : DisjointCopies e) {L U E V R : Layer W}
    (le : ∀ i, 18 ≤ charge (dataWires (e i)) [L,U,E,V,R]) :
    18*k + charge (outside e) [L,U,E,V,R] ≤
      2 * (L.cost + U.cost + E.cost + V.cost + R.cost) := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  rw [Finset.sum_const_nat (m := 18) (by intros; rfl),Finset.card_univ,Fintype.card_fin] at a
  have b := ambient_sum d [L,U,E,V,R]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
  omega

private theorem idle_of_zero {D : W → Prop} {t : List (Layer W)} (h : charge D t = 0)
    (A : Layer W) (ha : A ∈ t) (w : W) (hw : D w) : A.Idle w := by
  classical
  have le (u : List (Layer W)) (m : A ∈ u) : endpoints D A ≤ charge D u := by
    induction u with
    | nil => simp at m
    | cons B u ih =>
      change endpoints D A ≤ endpoints D B + charge D u
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_add_right _ _
      exact (ih m).trans (Nat.le_add_left _ _)
  have z := (le t ha).trans h.le
  unfold endpoints at z
  constructor
  · rintro ⟨v,g⟩
    have p : 0 < (A.edges.filter fun p => D p.1).card :=
      Finset.card_pos.mpr ⟨(w,v),Finset.mem_filter.mpr ⟨Layer.mem_edges.mpr g,hw⟩⟩
    omega
  rintro ⟨v,g⟩
  have p : 0 < (A.edges.filter fun p => D p.2).card :=
    Finset.card_pos.mpr ⟨(v,w),Finset.mem_filter.mpr ⟨Layer.mem_edges.mpr g,hw⟩⟩
  omega

theorem tight_of_local (d : DisjointCopies e) {L U E V R : Layer W}
    (le : ∀ i, 18 ≤ charge (dataWires (e i)) [L,U,E,V,R])
    (cap : L.cost + U.cost + E.cost + V.cost + R.cost ≤ 9*k) :
    (∀ i, charge (dataWires (e i)) [L,U,E,V,R] = 18) ∧
    (∀ A ∈ [L,U,E,V,R], ∀ w, outside e w → A.Idle w) := by
  have b := ambient_of_local d le
  refine ⟨?_,idle_of_zero (D := outside e) (by omega)⟩
  intro i
  apply Nat.le_antisymm _ (le i)
  by_contra bad
  have a := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j)
    ⟨i,Finset.mem_univ _,Nat.lt_of_not_ge bad⟩
  rw [Finset.sum_const_nat (m := 18) (by intros; rfl),Finset.card_univ,Fintype.card_fin] at a
  have total := ambient_sum d [L,U,E,V,R]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at total
  omega

/-- At equality, a block which exchanges any gates with other blocks
must have crossings of both alternating temporal orders. -/
theorem tight_cross (inj : Function.Injective (e i)) {L U E V R : Layer W}
    (h : Diagonal (e i) [L,U,E,V,R])
    (eq : charge (dataWires (e i)) [L,U,E,V,R] = 18)
    (pos : 0 < cross (dataWires (e i)) [L,U,E,V,R]) :
    4 ≤ cross (dataWires (e i)) [L,U,E,V,R] ∧
    Sandwich (dataWires (e i)) [L,U,E,V,R] ∧
    Sandwich (dataWires (e i)) (transpose [L,U,E,V,R]) := by
  have no : ¬Sparse (e i) [L,U,E,V,R] := fun a => by
    have := sparse_bound inj h a
    omega
  have both : ¬(¬Sandwich (dataWires (e i)) [L,U,E,V,R] ∨
      ¬Sandwich (dataWires (e i)) (transpose [L,U,E,V,R])) := fun a => by
    have := timed_bound inj h a
    omega
  push Not at both
  refine ⟨?_,both⟩
  by_contra low
  exact no (sparse_of_three (by omega))

def schedule : List (BorrowedExample.Layer 5) :=
  [[(0,2),(3,4)],[(2,1),(3,0)],[(4,1)],[(2,0),(4,3)],[(0,3),(1,2)]]

theorem schedule_correct (s : State (Fin 5)) :
    BorrowedExample.run s schedule = target s := by
  have test : ∀ a b c d e : Bool, ∀ i : Fin 5,
      BorrowedExample.run (five a b c d e) schedule i = target (five a b c d e) i := by
    decide +kernel
  have eta : five (s 0) (s 1) (s 2) (s 3) (s 4) = s := by funext j; fin_cases j <;> rfl
  simpa only [eta] using funext (test (s 0) (s 1) (s 2) (s 3) (s 4))

private theorem as_counted (l : BorrowedExample.Layer 5) (m : BorrowedExample.Matching l) :
    ∃ A : Layer (Fin 5), (∀ s, A.act s = BorrowedExample.stepBit s l) ∧ A.cost ≤ l.length := by
  obtain ⟨A,g,h⟩ := as_relation l m
  have eq : A.edges = l.toFinset := by
    ext ⟨i,j⟩
    simp [g]
  exact ⟨A,h,by rw [Layer.cost,eq]; exact List.toFinset_card_le l⟩

theorem schedule_layers : ∃ L U E V R : Layer (Fin 5),
    (∀ s, eval [L,U,E,V,R] s = target s) ∧
    L.cost + U.cost + E.cost + V.cost + R.cost = 9 := by
  obtain ⟨L,l,lc⟩ := as_counted [(0,2),(3,4)] (by decide)
  obtain ⟨U,u,uc⟩ := as_counted [(2,1),(3,0)] (by decide)
  obtain ⟨E,a,ec⟩ := as_counted [(4,1)] (by decide)
  obtain ⟨V,v,vc⟩ := as_counted [(2,0),(4,3)] (by decide)
  obtain ⟨R,r,rc⟩ := as_counted [(0,3),(1,2)] (by decide)
  have eq : ∀ s, eval [L,U,E,V,R] s = target s := by
    intro s
    simp only [eval,r,v,a,u,l]
    exact schedule_correct s
  refine ⟨L,U,E,V,R,eq,Nat.le_antisymm ?_ (data_lower L U E V R eq)⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lc uc) ec) vc) rc

theorem ambient_upper (d : DisjointCopies e) :
    ∃ L U E V R : Layer W,
      (∀ i, Diagonal (e i) [L,U,E,V,R]) ∧
      (∀ s w, outside e w → eval [L,U,E,V,R] s w = s w) ∧
      L.cost + U.cost + E.cost + V.cost + R.cost = 9*k := by
  obtain ⟨A,B,C,D,F,h,c⟩ := schedule_layers
  let t := [parallel d A,parallel d B,parallel d C,parallel d D,parallel d F]
  have action (s : State W) (i : Fin k) : eval t s ∘ e i = target (s ∘ e i) := by
    simp only [t,eval,local_act]
    exact h _
  have fixed (s : State W) (w : W) (out : outside e w) : eval t s w = s w := by
    have no : ∀ i j, e i j ≠ w := fun i j eq => out ⟨i,j,eq⟩
    simp only [t,eval,off_act d no]
  refine ⟨parallel d A,parallel d B,parallel d C,parallel d D,parallel d F,
    fun i => ⟨fun s => action s i,?_⟩,fixed,?_⟩
  · intro s hs w hw
    change eval t s w = false
    by_cases out : outside e w
    · rw [fixed s w out,hs w hw]
    obtain ⟨j,a,rfl⟩ := not_not.mp out
    have z : s ∘ e j = fun _ => false := by
      funext u
      apply hs
      rintro ⟨v,eq⟩
      obtain rfl := (d eq).1
      exact hw ⟨a,rfl⟩
    have b := action s j
    rw [z] at b
    exact (congrFun b a).trans (by fin_cases a <;> rfl)
  simp only [parallel_cost,← Nat.mul_add,c,Nat.mul_comm k 9]

end
end Q1Grover.Borrowed.Sharp.Penalty
