import Q1Grover.BorrowedCut
import Q1Grover.BorrowedAllocation

/-! Parallel upper bounds for k copies of the same five-wire map.
The shared circuit type permits all cross-block gates. The constructions
below use disjoint copies, one borrowed wire per copy at depth four. -/

namespace Q1Grover.Borrowed.Copies

open BorrowedExample (target extend dataWires as_relation four_on_six data_correct)
open Cut (Index)

abbrev Wires (k b : Nat) := (Fin k × Index) ⊕ Fin b

variable {k b : Nat}

def block (i : Fin k) (j : Index) : Wires k b := .inl (i,j)

def goal (s : State (Wires k b)) : State (Wires k b)
  | .inl (i,j) => target (s ∘ block i) j
  | .inr a => s (.inr a)

theorem block_inj (i : Fin k) : Function.Injective (block (b := b) i) := by
  intro j j' h
  exact congrArg Prod.snd (Sum.inl.inj h)

theorem supported (i : Fin k) (s : State (Wires k b)) (h : Clean (dataWires (block i)) s) :
    Clean (dataWires (block i)) (goal s) := by
  rintro (⟨t,j⟩|a) outside
  · have ne : i ≠ t := by
      rintro rfl
      exact outside ⟨j,rfl⟩
    have zero : s ∘ block t = fun _ => false := by
      funext r
      apply h
      rintro ⟨l,eq⟩
      exact ne (congrArg Prod.fst (Sum.inl.inj eq))
    rw [goal,zero]
    fin_cases j <;> rfl
  exact h _ outside

section Parallel

variable {W α I : Type}

/-- The two indices can be recovered from the selected wire. -/
def DisjointCopies (e : I → α → W) :=
  ∀ ⦃i t a c⦄, e i a = e t c → i = t ∧ a = c

def parallel {e : I → α → W} (h : DisjointCopies e) (A : Layer α) : Layer W where
  gate x y := ∃ i a c, A.gate a c ∧ e i a = x ∧ e i c = y
  out_eq := by
    rintro x y z ⟨i,a,c,p,rfl,rfl⟩ ⟨t,d,f,q,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := h eq
    rw [A.out_eq p q]
  in_eq := by
    rintro x y z ⟨i,a,c,p,rfl,rfl⟩ ⟨t,d,f,q,rfl,eq⟩
    obtain ⟨rfl,rfl⟩ := h eq
    rw [A.in_eq p q]
  separate := by
    rintro x y z ⟨i,a,c,p,rfl,rfl⟩ ⟨t,d,f,q,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := h eq
    exact A.separate p q

theorem local_act {e : I → α → W} (h : DisjointCopies e) (A : Layer α)
    (s : State W) (i : I) : (parallel h A).act s ∘ e i = A.act (s ∘ e i) := by
  funext j
  rw [Function.comp_apply]
  by_cases hj : A.Target j
  · obtain ⟨a,g⟩ := hj
    have u : (parallel h A).gate (e i a) (e i j) := ⟨i,a,j,g,rfl,rfl⟩
    rw [Layer.hit u,Layer.hit g]
    rfl
  have no : ¬(parallel h A).Target (e i j) := by
    rintro ⟨_,t,d,f,q,_,eq⟩
    exact hj ⟨d,(h eq).2 ▸ q⟩
  rw [Layer.keep hj, Layer.keep no]
  rfl

theorem off_act {e : I → α → W} (h : DisjointCopies e) {x : W}
    (hx : ∀ i a, e i a ≠ x) (A : Layer α) (s : State W) :
    (parallel h A).act s x = s x := by
  apply Layer.keep
  rintro ⟨_,i,_,a,_,_,eq⟩
  exact hx i a eq

end Parallel

theorem parallel_cost {W α : Type} [Fintype W] [Fintype α]
    {e : Fin k → α → W} (d : DisjointCopies e) (A : Layer α) :
    (parallel d A).cost = k * A.cost := by
  classical
  let f := fun z : Fin k × (α × α) => (e z.1 z.2.1,e z.1 z.2.2)
  have inj : Function.Injective f := by
    intro z t h
    obtain ⟨i,a⟩ := d (congrArg Prod.fst h)
    exact Prod.ext i (Prod.ext a (d (congrArg Prod.snd h)).2)
  have eq : (parallel d A).edges = (Finset.univ ×ˢ A.edges).image f := by
    ext ⟨x,y⟩
    rw [Layer.mem_edges,Finset.mem_image]
    constructor
    · rintro ⟨i,a,c,g,rfl,rfl⟩
      exact ⟨(i,a,c),Finset.mem_product.mpr ⟨Finset.mem_univ _,Layer.mem_edges.mpr g⟩,rfl⟩
    · rintro ⟨⟨i,a,c⟩,t,h⟩
      obtain ⟨u,v⟩ := Prod.mk.inj h
      exact ⟨i,a,c,Layer.mem_edges.mp (Finset.mem_product.mp t).2,u,v⟩
  unfold Layer.cost
  rw [eq,Finset.card_image_of_injOn (fun _ _ _ _ h => inj h),Finset.card_product]
  simp

theorem data_copies : DisjointCopies (block (k := k) (b := b)) := by
  intro i t a c h
  exact Prod.mk.inj (Sum.inl.inj h)

/-- No extra wire is needed for five layers. -/
theorem five : ∃ L U E V R : Layer (Wires k b), ∀ s,
    R.act (V.act (E.act (U.act (L.act s)))) = goal s := by
  obtain ⟨L,_,hl⟩ := as_relation (n := 5) [(1,2),(3,4)] (by decide)
  obtain ⟨U,_,hu⟩ := as_relation (n := 5) [(0,3),(2,4)] (by decide)
  obtain ⟨E,_,he⟩ := as_relation (n := 5) [(0,1)] (by decide)
  obtain ⟨V,_,hv⟩ := as_relation (n := 5) [(2,1),(4,3)] (by decide)
  obtain ⟨R,_,hr⟩ := as_relation (n := 5) [(3,0),(2,4)] (by decide)
  have d := data_copies (k := k) (b := b)
  refine ⟨parallel d L, parallel d U, parallel d E, parallel d V, parallel d R, ?_⟩
  intro s
  funext x
  rcases x with ⟨i,j⟩|a
  · have local_eq : (parallel d R).act ((parallel d V).act ((parallel d E).act
        ((parallel d U).act ((parallel d L).act s)))) ∘ block i = target (s ∘ block i) := by
      rw [local_act, local_act, local_act, local_act, local_act, hr,hv,he,hu,hl]
      exact data_correct (s ∘ block i)
    exact congrFun local_eq j
  have no (i : Fin k) (j : Index) : block i j ≠ (Sum.inr a : Wires k b) := by
    simp [block]
  simp only [off_act d no,goal]

def six (h : k ≤ b) (i : Fin k) (j : Fin 6) : Wires k b :=
  if hj : j.val < 5 then block i ⟨j.val,hj⟩ else .inr ⟨i.val,i.isLt.trans_le h⟩

theorem six_copies (h : k ≤ b) : DisjointCopies (six h) := by
  intro i t a c eq
  unfold six block at eq
  split at eq <;> split at eq <;> simp at eq
  · exact ⟨eq.1,Fin.ext eq.2⟩
  · exact ⟨Fin.ext eq,Fin.ext (by omega)⟩

theorem six_input (h : k ≤ b) (i : Fin k) (s : State (Wires k b)) :
    s ∘ six h i = extend (s ∘ block i) (s (.inr ⟨i.val,i.isLt.trans_le h⟩)) := by
  funext j
  simp only [Function.comp_apply,six,extend]
  split <;> rfl

private theorem six_bound (M : Layer (Fin 6)) : M.cost ≤ 3 := by
  classical
  have dis : Disjoint (Finset.univ.filter M.Source) (Finset.univ.filter M.Target) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨_,g⟩ := (Finset.mem_filter.mp hi).2
    exact Layer.not_target g (Finset.mem_filter.mp ht).2
  have le := Finset.card_le_univ ((Finset.univ.filter M.Source) ∪
    (Finset.univ.filter M.Target))
  rw [Finset.card_union_of_disjoint dis,M.source_card,M.target_card,Fintype.card_fin] at le
  omega

/-- Borrowed wires beyond k may be idle, with no promise on their input. -/
theorem four_le (h : k ≤ b) : ∃ L U V R : Layer (Wires k b),
    (∀ s, run L U V R s = goal s) ∧ L.cost + U.cost + V.cost + R.cost ≤ 12*k := by
  obtain ⟨L,U,V,R,eq⟩ := four_on_six
  have d := six_copies h
  refine ⟨parallel d L,parallel d U,parallel d V,parallel d R,?_,?_⟩
  case refine_2 =>
    simp only [parallel_cost,← Nat.mul_add]
    rw [Nat.mul_comm 12]
    exact Nat.mul_le_mul_left k (by
      have := six_bound L
      have := six_bound U
      have := six_bound V
      have := six_bound R
      omega)
  intro s
  have same (i : Fin k) :
      run (parallel d L) (parallel d U) (parallel d V) (parallel d R) s ∘ six h i =
        goal s ∘ six h i := by
    simp only [run,local_act]
    rw [six_input, six_input]
    exact eq _ _
  funext x
  rcases x with ⟨i,j⟩|a
  · have pos : six h i ⟨j.val, by omega⟩ = .inl (i,j) := by simp [six,block]
    rw [← pos]
    exact congrFun (same i) _
  by_cases y : ∃ i j, six h i j = .inr a
  · obtain ⟨i,j,hj⟩ := y
    rw [← hj]
    exact congrFun (same i) j
  have no (i : Fin k) (j : Fin 6) : six h i j ≠ .inr a := fun e => y ⟨i,j,e⟩
  simp only [run,off_act d no,goal]

theorem four (h : k ≤ b) : ∃ L U V R : Layer (Wires k b), ∀ s,
    run L U V R s = goal s := by
  obtain ⟨_,_,_,_,act,_⟩ := four_le h
  exact ⟨_,_,_,_,act⟩

end Q1Grover.Borrowed.Copies
