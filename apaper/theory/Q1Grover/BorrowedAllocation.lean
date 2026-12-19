import Q1Grover.BorrowedExpansion
import Q1Grover.BorrowedCost
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-! Exact resource counts and finite wire allocation for the two relay orientations. -/

namespace Q1Grover.Borrowed

open Layer Classical
noncomputable section
variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

def usedBorrowed (D : W → Prop) (L U V R : Layer W) : Finset W :=
  Finset.univ.filter fun a => ¬D a ∧ ¬(L.Idle a ∧ U.Idle a ∧ V.Idle a ∧ R.Idle a)

theorem usedBorrowed_le (D : W → Prop) (L U V R : Layer W) :
    (usedBorrowed D L U V R).card ≤ borrowedCount D :=
  Finset.card_le_card fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩

theorem Layer.cost_join (h : L.Apart R) : (L.join R h).cost = L.cost + R.cost := by
  have eq : (L.join R h).edges = L.edges ∪ R.edges := by
    ext e
    simp only [mem_edges, Finset.mem_union]
    rfl
  unfold cost
  rw [eq]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    fun _ u v => (h (mem_edges.mp v)).1.1 ⟨_,mem_edges.mp u⟩)

theorem Layer.source_card (M : Layer W) :
    (Finset.univ.filter M.Source).card = M.cost := by
  have eq : Finset.univ.filter M.Source = M.edges.image Prod.fst := by
    ext i
    simp [Finset.mem_image, Source]
  rw [eq]
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  exact Prod.ext e (M.out_eq (e ▸ mem_edges.mp hx) (mem_edges.mp hy))

theorem Layer.target_card (M : Layer W) :
    (Finset.univ.filter M.Target).card = M.cost := by
  have eq : Finset.univ.filter M.Target = M.edges.image Prod.snd := by
    ext i
    simp [Finset.mem_image, Target]
  rw [eq]
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  exact Prod.ext (M.in_eq (e ▸ mem_edges.mp hx) (mem_edges.mp hy)) e

namespace Relay
variable (p : Relay D A) (q : Relay D B)

omit [Fintype W] in
theorem put_source (i : W) : p.put.Source i ↔ A.Source i := by
  constructor
  · rintro ⟨a,f⟩
    obtain ⟨j,g⟩ := (p.paired a).mp ⟨_,f⟩
    exact ⟨j,(p.path i j).mpr ⟨_,f,g⟩⟩
  rintro ⟨j,t⟩
  obtain ⟨a,f,_⟩ := (p.path i j).mp t
  exact ⟨a,f⟩

omit [Fintype W] in
theorem send_target (j : W) : p.send.Target j ↔ A.Target j := by
  constructor
  · rintro ⟨a,g⟩
    obtain ⟨i,f⟩ := (p.paired a).mpr ⟨_,g⟩
    exact ⟨i,(p.path i j).mpr ⟨_,f,g⟩⟩
  rintro ⟨i,t⟩
  obtain ⟨a,_,g⟩ := (p.path i j).mp t
  exact ⟨a,g⟩

theorem put_cost : p.put.cost = A.cost := by
  rw [← source_card, ← source_card A, show p.put.Source = A.Source from
    funext fun i => propext (p.put_source i)]

theorem send_cost : p.send.cost = A.cost := by
  rw [← target_card, ← target_card A, show p.send.Target = A.Target from
    funext fun j => propext (p.send_target j)]

omit [Fintype W] in
theorem idle_iff (c : p.Compatible q) (l : Only D L) (h : L.Apart (p.mixed q c))
    {a : W} (ha : ¬D a) :
    (L.join (p.mixed q c) h).Idle a ↔ ¬p.put.Target a ∧ ¬q.put.Target a := by
  constructor
  · intro idle
    refine ⟨fun ⟨_,f⟩ => idle.2 ⟨_,.inr (.inl f)⟩,fun t => ?_⟩
    obtain ⟨_,g⟩ := (q.paired a).mp t
    exact idle.1 ⟨_,.inr (.inr g)⟩
  rintro ⟨u,v⟩
  constructor
  · rintro ⟨_,f|f|f⟩
    · exact ha (l f).1
    · exact ha (p.src f).1
    · exact v ((q.paired a).mpr ⟨_,f⟩)
  · rintro ⟨_,f|f|f⟩
    · exact ha (l f).2
    · exact u ⟨_,f⟩
    · exact ha (q.dst f).2

end Relay

namespace Expansion
variable (e : Expansion D L U V R A B)

theorem used_eq :
    usedBorrowed D e.first e.second e.third e.fourth =
      Finset.univ.filter e.a.put.Target ∪ Finset.univ.filter e.b.put.Target := by
  ext a
  simp only [usedBorrowed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases ha : D a
  · have x : ¬e.a.put.Target a := fun ⟨_,f⟩ => (e.a.src f).2 ha
    have y : ¬e.b.put.Target a := fun ⟨_,f⟩ => (e.b.src f).2 ha
    simp [ha,x,y]
  unfold first second third fourth
  rw [Relay.idle_iff _ _ _ e.l _ ha, Relay.idle_iff _ _ _ e.u _ ha,
      Relay.idle_iff _ _ _ e.v _ ha, Relay.idle_iff _ _ _ e.r _ ha]
  tauto

theorem width :
    (usedBorrowed D e.first e.second e.third e.fourth).card = A.cost + B.cost := by
  rw [e.used_eq, Finset.card_union_of_disjoint, target_card, target_card,
    e.a.put_cost, e.b.put_cost]
  exact Finset.disjoint_left.mpr fun a f g =>
    e.c.1 a (Finset.mem_filter.mp f).2 (Finset.mem_filter.mp g).2

include e in
theorem capacity : A.cost + B.cost ≤ borrowedCount D :=
  e.width.symm.trans_le (usedBorrowed_le _ _ _ _ _)

theorem gate_count :
    e.first.cost + e.second.cost + e.third.cost + e.fourth.cost =
      L.cost + U.cost + V.cost + R.cost + 4 * (A.cost + B.cost) := by
  simp only [first, second, third, fourth, Relay.mixed, cost_join, Relay.put_cost,
    Relay.send_cost]
  omega

/-- The same trimmed relay count witnesses both budgets. -/
theorem reexpand_cost (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    let X := U.diff V
    let Y := V.diff U
    let n := relayCount D L U V R
    ∃ A B, ∃ p : Expansion D (L.restrict D) (X.restrict D) (Y.restrict D) (R.restrict D) A B,
      run p.first p.second p.third p.fourth = run L U V R ∧
      A.cost + B.cost = n ∧ (usedBorrowed D p.first p.second p.third p.fourth).card = n ∧
      p.first.cost + p.second.cost + p.third.cost + p.fourth.cost ≤
        L.cost + U.cost + V.cost + R.cost := by
  have ft := f
  have gt := g
  rw [← trim L U V R] at ft gt
  have t := protect ft gt
  have h := t.shape (diff_reduced U V)
  have k := t.rev.shape (diff_reduced V U)
  let p := projected h k
  refine ⟨_,_,p,(reexpand h k ft gt).trans (trim L U V R),
    (relayCount_eq h k).symm,p.width.trans (relayCount_eq h k).symm,?_⟩
  rw [p.gate_count]
  have diff (M N : Layer W) : (M.diff N).cost ≤ M.cost :=
    Finset.card_le_card fun _ e => mem_edges.mpr (mem_edges.mp e).1
  exact (relay_budget h k).2.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (diff U V))
      (diff V U)) (Nat.le_refl _))

end Expansion

/-- Both alternatives use the same `n`, computed on the original circuit. -/
theorem four_and_five_cost (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    let n := relayCount D L U V R
    let total := L.cost + U.cost + V.cost + R.cost
    n ≤ borrowedCount D ∧
    (∃ P Q S T : Layer W, run P Q S T = run L U V R ∧
      (usedBorrowed D P Q S T).card = n ∧ P.cost + Q.cost + S.cost + T.cost ≤ total) ∧
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧
      (L.restrict D).cost + X.cost + Y.cost + Z.cost + (R.restrict D).cost + 3 * n ≤ total ∧
      ∀ s, run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  obtain ⟨_,_,p,eq,_,width,cost⟩ := Expansion.reexpand_cost f g
  obtain ⟨bound,five⟩ := four_to_five_cost f g
  exact ⟨bound,⟨_,_,_,_,eq,width,cost⟩,five⟩

/-- Abstract endpoint constraints for one row of the table in §3. -/
def RowFits (A L U V R : Layer W) : Prop :=
  ∀ ⦃i j⦄, A.gate i j →
    (L.Idle i ∧ V.Idle i ∧ ¬U.Target i) ∧ (U.Idle j ∧ R.Idle j ∧ ¬V.Source j)

namespace Relay

theorem edge_gate (x : A.edges) : A.gate x.val.1 x.val.2 := mem_edges.mp x.property

theorem edge_fst {x y : A.edges} (h : x.val.1 = y.val.1) : x = y :=
  Subtype.ext (Prod.ext h (A.out_eq (h ▸ edge_gate x) (edge_gate y)))

theorem edge_snd {x y : A.edges} (h : x.val.2 = y.val.2) : x = y :=
  Subtype.ext (Prod.ext (A.in_eq (h ▸ edge_gate x) (edge_gate y)) h)

/-- Route an edge through its assigned non-data wire. -/
def assign (only : Only D A) (w : A.edges → W) (inj : Function.Injective w)
    (outside : ∀ x, ¬D (w x)) : Relay D A where
  put := {
    gate := fun i a => ∃ x, x.val.1 = i ∧ w x = a
    out_eq := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
      exact congrArg w (edge_fst e.symm)
    in_eq := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,e⟩
      rw [inj e]
    separate := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
      exact outside x (e ▸ (only (edge_gate y)).1) }
  send := {
    gate := fun a j => ∃ x, w x = a ∧ x.val.2 = j
    out_eq := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
      rw [inj e]
    in_eq := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,e⟩
      exact congrArg w (edge_snd e.symm)
    separate := by
      rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
      exact outside y (e.symm ▸ (only (edge_gate x)).2) }
  src := by
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨(only (edge_gate x)).1,outside x⟩
  dst := by
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨outside x,(only (edge_gate x)).2⟩
  paired := by
    intro a
    constructor
    · rintro ⟨_,x,_,e⟩
      exact ⟨_,x,e,rfl⟩
    · rintro ⟨_,x,e,_⟩
      exact ⟨_,x,rfl,e⟩
  path := by
    intro i j
    constructor
    · intro g
      let x : A.edges := ⟨(i,j),mem_edges.mpr g⟩
      exact ⟨w x,⟨x,rfl,rfl⟩,x,rfl,rfl⟩
    · rintro ⟨_,⟨x,rfl,rfl⟩,y,e,rfl⟩
      rw [inj e]
      exact edge_gate x

omit [Fintype W] in
theorem fits_of_row (p : Relay D A) (h : RowFits A L U V R) : p.Fits L U V R := by
  constructor
  · intro i a f
    obtain ⟨j,g⟩ := (p.paired a).mp ⟨_,f⟩
    exact (h ((p.path i j).mpr ⟨_,f,g⟩)).1
  intro a j g
  obtain ⟨i,f⟩ := (p.paired a).mpr ⟨_,g⟩
  exact (h ((p.path i j).mpr ⟨_,f,g⟩)).2

end Relay

namespace Expansion

/-- The sum tags keep coincident A and B gates distinct. No enumeration
or ordering of the underlying wires is required. -/
def allocate (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R)
    (a : Only D A) (b : Only D B) (fa : RowFits A L U V R) (fb : RowFits B R V U L)
    (ab : ∀ i, A.Source i → B.Target i → False)
    (ba : ∀ i, B.Source i → A.Target i → False)
    (bound : A.cost + B.cost ≤ borrowedCount D) : Expansion D L U V R A B := by
  let pool := Finset.univ.filter fun x => ¬D x
  have h : Fintype.card (↥A.edges ⊕ ↥B.edges) ≤ Fintype.card ↥pool := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact bound
  let w := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  let f := fun x => (w x).val
  have inj : Function.Injective f := fun _ _ e => w.injective (Subtype.ext e)
  have out (x) : ¬D (f x) := (Finset.mem_filter.mp (w x).property).2
  let p := Relay.assign a (fun x => f (.inl x))
    (fun _ _ e => Sum.inl.inj (inj e)) (fun _ => out _)
  let q := Relay.assign b (fun x => f (.inr x))
    (fun _ _ e => Sum.inr.inj (inj e)) (fun _ => out _)
  refine ⟨l,u,v,r,p,q,p.fits_of_row fa,q.fits_of_row fb,?_,?_,?_⟩
  · rintro _ ⟨_,x,_,e⟩ ⟨_,y,_,t⟩
    have bad : Sum.inl x = Sum.inr y := inj (e.trans t.symm)
    cases bad
  · exact fun i s t => ab i ((p.put_source i).mp s) ((q.send_target i).mp t)
  · exact fun i s t => ba i ((q.put_source i).mp s) ((p.send_target i).mp t)

/-- Capacity is the only remaining condition once the data constraints hold. -/
theorem exists_iff (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R)
    (a : Only D A) (b : Only D B) (fa : RowFits A L U V R) (fb : RowFits B R V U L)
    (ab : ∀ i, A.Source i → B.Target i → False)
    (ba : ∀ i, B.Source i → A.Target i → False) :
    Nonempty (Expansion D L U V R A B) ↔ A.cost + B.cost ≤ borrowedCount D :=
  ⟨fun ⟨p⟩ => p.capacity,fun bound => ⟨allocate l u v r a b fa fb ab ba bound⟩⟩

end Expansion
end
end Q1Grover.Borrowed
