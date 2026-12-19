import Q1Grover.BorrowedDepth
import Q1Grover.BorrowedExample
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Dedup

/-! Connect the relational matching model to the five-wire certificate.
The lower bound at depth three permits *any* set of additional wires. -/

namespace Q1Grover.BorrowedExample

open Borrowed (State)

variable {n : Nat} {W : Type}

private theorem endpoint {i j : Fin n} {l : Layer n} (h : (i,j) ∈ l) :
    i ∈ endpoints l ∧ j ∈ endpoints l :=
  ⟨List.mem_flatMap.mpr ⟨(i,j), h, by simp⟩, List.mem_flatMap.mpr ⟨(i,j), h, by simp⟩⟩

private theorem endpoint_cases {w : Fin n} {l : Layer n} (h : w ∈ endpoints l) :
    ∃ i j, (i,j) ∈ l ∧ (w = i ∨ w = j) := by
  obtain ⟨⟨i,j⟩,g,m⟩ := List.mem_flatMap.mp h
  exact ⟨i,j,g, by simpa using m⟩

private theorem matching_of_rel {l : Layer n} (A : Borrowed.Layer (Fin n))
    (d : l.Nodup) (h : ∀ i j, (i,j) ∈ l → A.gate i j) : Matching l := by
  induction l with
  | nil => exact List.nodup_nil
  | cons g l ih =>
    obtain ⟨i,j⟩ := g
    obtain ⟨no,dl⟩ := List.nodup_cons.mp d
    have f := h i j (by simp)
    have ht (a b) (e : (a,b) ∈ l) := h a b (List.mem_cons_of_mem _ e)
    have ni : i ∉ endpoints l := by
      intro hi
      obtain ⟨a,b,g,rfl|rfl⟩ := endpoint_cases hi
      · exact no ((A.out_eq (ht _ _ g) f) ▸ g)
      · exact A.separate (ht _ _ g) f
    have nj : j ∉ endpoints l := by
      intro hj
      obtain ⟨a,b,g,rfl|rfl⟩ := endpoint_cases hj
      · exact A.separate f (ht _ _ g)
      · exact no ((A.in_eq (ht _ _ g) f) ▸ g)
    change (i :: j :: endpoints l).Nodup
    exact List.nodup_cons.mpr ⟨by simp [Borrowed.Layer.ne f, ni],
      List.nodup_cons.mpr ⟨nj, ih dl ht⟩⟩

private def single (i j : Fin n) (h : i ≠ j) : Borrowed.Layer (Fin n) where
  gate a b := a = i ∧ b = j
  out_eq f g := f.2.trans g.2.symm
  in_eq f g := f.1.trans g.1.symm
  separate f g := h (g.1.symm.trans f.2)

/-- Within a legal layer, sequential bit updates have simultaneous semantics. -/
theorem as_relation (l : Layer n) (m : Matching l) :
    ∃ A : Borrowed.Layer (Fin n), (∀ i j, A.gate i j ↔ (i,j) ∈ l) ∧
      ∀ x, A.act x = stepBit x l := by
  induction l with
  | nil =>
    exact ⟨Borrowed.Layer.empty, fun i j => by simp [Borrowed.Layer.empty],
      fun x => Borrowed.Layer.empty_act x⟩
  | cons g l ih =>
    obtain ⟨i,j⟩ := g
    change (i :: j :: endpoints l).Nodup at m
    obtain ⟨ni, mt⟩ := List.nodup_cons.mp m
    obtain ⟨nj, ml⟩ := List.nodup_cons.mp mt
    have ne : i ≠ j := fun e => ni (List.mem_cons.mpr (.inl e))
    have ni' : i ∉ endpoints l := fun e => ni (List.mem_cons_of_mem _ e)
    obtain ⟨A,gates,act⟩ := ih ml
    have free (w : Fin n) (hw : w ∉ endpoints l) : A.Idle w :=
      ⟨fun ⟨_,u⟩ => hw (endpoint ((gates _ _).mp u)).1,
       fun ⟨_,u⟩ => hw (endpoint ((gates _ _).mp u)).2⟩
    let G := single i j ne
    have apart : A.Apart G := by
      rintro u v ⟨rfl,rfl⟩
      exact ⟨free _ ni', free _ nj⟩
    refine ⟨G.join A apart.symm, ?_, ?_⟩
    · intro u v
      change (u = i ∧ v = j ∨ A.gate u v) ↔ _
      simp [gates]
    intro x
    have one : G.act x = stepBit x [(i,j)] := by
      funext k
      by_cases e : k = j
      · subst k
        rw [Borrowed.Layer.hit (L := G) (i := i) ⟨rfl,rfl⟩]
        simp [stepBit]
      have no : ¬ G.Target k := fun ⟨_,t⟩ => e t.2
      rw [Borrowed.Layer.keep no]
      simp [stepBit, e]
    rw [Borrowed.Layer.join_act, act, one]
    rfl

/-- Enumerating the relation introduces neither repetitions nor extra gates. -/
theorem as_list (A : Borrowed.Layer (Fin n)) :
    ∃ l : Layer n, Matching l ∧ ∀ x, stepBit x l = A.act x := by
  classical
  let s := Finset.univ.filter fun g : Fin n × Fin n => A.gate g.1 g.2
  have mem (i j) : (i,j) ∈ s.toList ↔ A.gate i j := by simp [s]
  have m := matching_of_rel A s.nodup_toList (fun i j => (mem i j).mp)
  obtain ⟨B,g,h⟩ := as_relation s.toList m
  have eq : B.gate = A.gate := funext fun i => funext fun j =>
    propext ((g i j).trans (mem i j))
  have e : B = A := by cases B; cases A; simp_all
  exact ⟨s.toList,m,fun x => by rw [← h, e]⟩

theorem no_four_rel (L U V R : Borrowed.Layer (Fin 5)) :
    ¬ ∀ x, Borrowed.run L U V R x = target x := by
  obtain ⟨l,hl,fl⟩ := as_list L
  obtain ⟨u,hu,fu⟩ := as_list U
  obtain ⟨v,hv,fv⟩ := as_list V
  obtain ⟨r,hr,fr⟩ := as_list R
  intro eq
  apply no_four hl hu hv hr
  intro x
  change stepBit (stepBit (stepBit (stepBit x l) u) v) r = _
  rw [fl, fu, fv, fr]
  exact eq x

def dataWires (e : Fin n → W) (w : W) := ∃ i, e i = w

def induced {e : Fin n → W} (inj : Function.Injective e) (A : Borrowed.Layer W) :
    Borrowed.Layer (Fin n) where
  gate i j := A.gate (e i) (e j)
  out_eq f g := inj (A.out_eq f g)
  in_eq f g := inj (A.in_eq f g)
  separate f g := A.separate f g

theorem induced_act {e : Fin n → W} (inj : Function.Injective e)
    (A : Borrowed.Layer W) (s : State W) :
    (A.restrict (dataWires e)).act s ∘ e = (induced inj A).act (s ∘ e) := by
  funext j
  rw [Function.comp_apply]
  by_cases ht : (induced inj A).Target j
  · obtain ⟨i,g⟩ := ht
    have u : (A.restrict (dataWires e)).gate (e i) (e j) := ⟨g,⟨i,rfl⟩,⟨j,rfl⟩⟩
    rw [Borrowed.Layer.hit u, Borrowed.Layer.hit g]
    rfl
  have no : ¬(A.restrict (dataWires e)).Target (e j) := by
    rintro ⟨_,g,⟨i,rfl⟩,_⟩
    exact ht ⟨i,g⟩
  rw [Borrowed.Layer.keep no, Borrowed.Layer.keep ht]
  rfl

/-- Strict return and the five specified data outputs exclude three layers
for any number of borrowed wires, in any positions. -/
theorem no_three {e : Fin 5 → W} (inj : Function.Injective e)
    (L U V : Borrowed.Layer W)
    (restore : Borrowed.Restores (dataWires e) (Borrowed.run L U V .empty)) :
    ¬ ∀ s, Borrowed.run L U V .empty s ∘ e = target (s ∘ e) := by
  classical
  intro eq
  have ind : Borrowed.Independent (dataWires e) (Borrowed.run L U V .empty) := by
    rintro s t st _ ⟨i,rfl⟩
    have a : s ∘ e = t ∘ e := funext fun j => st _ ⟨j,rfl⟩
    exact congrFun ((eq s).trans ((congrArg target a).trans (eq t).symm)) i
  apply no_four_rel (induced inj L) (induced inj U) (induced inj V) .empty
  intro x
  let s : State W := fun w => if h : dataWires e w then x (Classical.choose h) else false
  have ext : s ∘ e = x := by
    funext i
    have hi : dataWires e (e i) := ⟨i,rfl⟩
    simp only [Function.comp_apply, s, dif_pos hi, inj (Classical.choose_spec hi)]
  have y := eq s
  rw [Borrowed.three_delete restore ind, Borrowed.run, Borrowed.Layer.empty_act,
      induced_act inj, induced_act inj, induced_act inj, ext] at y
  simpa only [Borrowed.run, Borrowed.Layer.empty_act] using y

theorem four_on_six :
    ∃ L U V R : Borrowed.Layer (Fin 6), ∀ x y,
      Borrowed.run L U V R (extend x y) = extend (target x) y := by
  obtain ⟨L,_,hl⟩ := as_relation (n := 6) [(1,2),(3,4),(0,5)] (by decide)
  obtain ⟨U,_,hu⟩ := as_relation (n := 6) [(0,3),(2,4),(5,1)] (by decide)
  obtain ⟨V,_,hv⟩ := as_relation (n := 6) [(2,1),(4,3),(0,5)] (by decide)
  obtain ⟨R,_,hr⟩ := as_relation (n := 6) [(3,0),(2,4),(5,1)] (by decide)
  refine ⟨L,U,V,R, fun x y => ?_⟩
  rw [Borrowed.run, hl, hu, hv, hr]
  exact borrowed_correct x y

end Q1Grover.BorrowedExample
