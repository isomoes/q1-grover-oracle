import Q1Grover.BorrowedDepth
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! Gate accounting for the four-to-five reduction. Each layer pays for
its retained gates and for both orientations of the active relays. -/

namespace Q1Grover.Borrowed

open Layer Classical
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R : Layer W}

def Layer.edges (M : Layer W) : Finset (W × W) :=
  Finset.univ.filter fun e => M.gate e.1 e.2

def Layer.cost (M : Layer W) := M.edges.card

@[simp] theorem Layer.mem_edges {e : W × W} : e ∈ L.edges ↔ L.gate e.1 e.2 := by
  simp [edges]

private theorem split_cost (M : Layer W) (P : W → W → Prop) :
    (M.filter P).cost + (M.filter fun i j => ¬P i j).cost = M.cost := by
  have eq (Q : W → W → Prop) :
      (M.filter Q).edges = M.edges.filter (fun e => Q e.1 e.2) := by
    ext e
    simp only [mem_edges, Finset.mem_filter]
    rfl
  unfold cost
  rw [eq, eq]
  convert Finset.card_filter_add_card_filter_not (s := M.edges)
    (fun e : W × W => P e.1 e.2) using 1
  congr 3

private theorem join_cost (h : L.Apart R) : (L.join R h).cost = L.cost + R.cost := by
  have eq : (L.join R h).edges = L.edges ∪ R.edges := by
    ext e
    simp only [mem_edges, Finset.mem_union]
    rfl
  unfold cost
  rw [eq]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ u v => (h (mem_edges.mp v)).1.1 ⟨_,mem_edges.mp u⟩

private theorem count_rel {α β : Type} {s : Finset α} {t : Finset β}
    (P : α → β → Prop) (ex : ∀ x ∈ s, ∃ y ∈ t, P x y)
    (inj : ∀ {x z y}, x ∈ s → z ∈ s → P x y → P z y → x = z) :
    s.card ≤ t.card := by
  let f : s → t := fun x => ⟨(ex x x.property).choose, (ex x x.property).choose_spec.1⟩
  have spec (x : s) : P x (f x) := (ex x x.property).choose_spec.2
  apply Finset.card_le_card_of_injective (f := f)
  intro x z e
  exact Subtype.ext (inj x.property z.property (e ▸ spec x : P x (f z)) (spec z))

private def incoming (D : W → Prop) (M : Layer W) :=
  M.filter fun i a => D i ∧ ¬D a

private def outgoing (D : W → Prop) (M : Layer W) :=
  M.filter fun a j => ¬D a ∧ D j

private theorem charge_in (h : Shape D L U V R) (M : Layer W)
    (sub : ∀ ⦃i a j⦄, ¬D a → L.gate i a → U.gate a j → M.gate i a) :
    (extra h).cost ≤ (incoming D M).cost := by
  apply count_rel (fun e p => e.1 = p.1)
  · intro e he
    obtain ⟨di,_,a,ha,f,g⟩ := mem_edges.mp he
    exact ⟨(e.1,a),mem_edges.mpr ⟨sub ha f g,di,ha⟩,rfl⟩
  intro x z y hx hz a b
  have eq := a.trans b.symm
  exact Prod.ext eq ((extra h).out_eq (eq ▸ mem_edges.mp hx) (mem_edges.mp hz))

private theorem charge_out (h : Shape D L U V R) (M : Layer W)
    (sub : ∀ ⦃i a j⦄, ¬D a → L.gate i a → U.gate a j → M.gate a j) :
    (extra h).cost ≤ (outgoing D M).cost := by
  apply count_rel (fun e p => e.2 = p.2)
  · intro e he
    obtain ⟨_,dj,a,ha,f,g⟩ := mem_edges.mp he
    exact ⟨(a,e.2),mem_edges.mpr ⟨sub ha f g,ha,dj⟩,rfl⟩
  intro x z y hx hz a b
  have eq := a.trans b.symm
  exact Prod.ext ((extra h).in_eq (eq ▸ mem_edges.mp hx) (mem_edges.mp hz)) eq

private theorem layer_budget (D : W → Prop) (M : Layer W) :
    (M.restrict D).cost + (incoming D M).cost + (outgoing D M).cost ≤ M.cost := by
  have a := split_cost M (fun i _ => D i)
  have b := split_cost (M.filter fun i _ => D i) (fun _ j => D j)
  have c := split_cost (M.filter fun i _ => ¬D i) (fun _ j => D j)
  have eq (P Q : W → Prop) :
      ((M.filter fun i _ => P i).filter fun _ j => Q j).edges =
        (M.filter fun i j => P i ∧ Q j).edges := by
    ext e
    simp [Layer.filter, and_assoc]
  unfold cost at b c
  rw [eq, eq] at b c
  unfold incoming outgoing restrict cost
  unfold cost at a
  omega

def borrowedCount (D : W → Prop) := (Finset.univ.filter fun a => ¬D a).card

private theorem wire_budget (D : W → Prop) (M : Layer W) :
    (incoming D M).cost + (outgoing D M).cost ≤ borrowedCount D := by
  have dis : Disjoint (incoming D M).edges (outgoing D M).edges := by
    apply Finset.disjoint_left.mpr
    intro e f g
    exact (mem_edges.mp g).2.1 (mem_edges.mp f).2.1
  unfold cost
  rw [← Finset.card_union_of_disjoint dis]
  apply count_rel (fun e a => M.gate e.1 e.2 ∧ (e.1 = a ∨ e.2 = a))
  · intro e he
    rcases Finset.mem_union.mp he with f|f
    · obtain ⟨g,_,ha⟩ := mem_edges.mp f
      exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,g,Or.inr rfl⟩
    · obtain ⟨g,ha,_⟩ := mem_edges.mp f
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,g,Or.inl rfl⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ a _ _ ⟨g,u|u⟩ ⟨t,v|v⟩ <;> dsimp at * <;> subst_vars
  · exact Prod.ext rfl (M.out_eq g t)
  · exact (M.separate t g).elim
  · exact (M.separate g t).elim
  · exact Prod.ext (M.in_eq g t) rfl

/-- The two orientations count separately even if their data gates coincide. -/
def relayCount (D : W → Prop) (L U V R : Layer W) : Nat :=
  (Finset.univ.filter fun e : W × W => Via D L (U.diff V) e.1 e.2).card +
  (Finset.univ.filter fun e : W × W => Via D R (V.diff U) e.1 e.2).card

theorem relayCount_eq (h : Shape D L (U.diff V) (V.diff U) R)
    (k : Shape D R (V.diff U) (U.diff V) L) :
    relayCount D L U V R = (extra h).cost + (extra k).cost := rfl

theorem relay_budget (h : Shape D L U V R) (k : Shape D R V U L) :
    (extra h).cost + (extra k).cost ≤ borrowedCount D ∧
    (L.restrict D).cost + (U.restrict D).cost + (V.restrict D).cost +
      (R.restrict D).cost + 4 * ((extra h).cost + (extra k).cost) ≤
        L.cost + U.cost + V.cost + R.cost := by
  have al := charge_in h L (fun _ _ _ _ f _ => f)
  have au := charge_out h U (fun _ _ _ _ _ g => g)
  have av := charge_in h V (fun _ _ _ a f g => (h a f g).1)
  have ar := charge_out h R (fun _ _ _ a f g => (h a f g).2.1)
  have br := charge_in k R (fun _ _ _ _ f _ => f)
  have bv := charge_out k V (fun _ _ _ _ _ g => g)
  have bu := charge_in k U (fun _ _ _ a f g => (k a f g).1)
  have bl := charge_out k L (fun _ _ _ a f g => (k a f g).2.1)
  refine ⟨(Nat.add_le_add al bl).trans (wire_budget D L), ?_⟩
  have l := layer_budget D L
  have u := layer_budget D U
  have v := layer_budget D V
  have r := layer_budget D R
  omega

/-- The placement in `schedule` preserves the sum of all four middle costs. -/
theorem schedule_cost (h : Shape D L U V R) (k : Shape D R V U L) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧
      X.cost + Y.cost + Z.cost =
        (U.restrict D).cost + (V.restrict D).cost + ((extra h).cost + (extra k).cost) ∧
      ∀ s, (V.restrict D).act ((extra k).act ((extra h).act ((U.restrict D).act s))) =
        Z.act (Y.act (X.act s)) := by
  let A := extra h
  let B := extra k
  let P := fun i (_ : W) => B.Source i
  let Q := fun (_ : W) j => ¬ B.Target j
  let first := A.filter P
  let rest := A.filter fun i j => ¬P i j
  let mid := rest.filter Q
  let last := rest.filter fun i j => ¬Q i j
  have left : (U.restrict D).Apart first := by
    rintro i j ⟨g, _, t⟩
    exact ⟨(extra_free t).1, (extra_free g).2⟩
  have right : (V.restrict D).Apart last := by
    rintro i j ⟨⟨g,_⟩, t⟩
    have hj : B.Target j := Classical.byContradiction t
    obtain ⟨_,f⟩ := hj
    exact ⟨(extra_free g).1, (extra_free f).2⟩
  have center : B.Apart mid := by
    rintro i j ⟨⟨g,src⟩,dst⟩
    exact ⟨⟨src, fun ⟨_,t⟩ => no_cross t g⟩, ⟨fun ⟨_,t⟩ => no_cross g t, dst⟩⟩
  have ho : Only D A := extra_only h
  have hr : Only D rest := ho.filter _
  refine ⟨_,_,_, (restrict_only D U).join (h := left) (ho.filter _),
    (extra_only k).join (h := center) (hr.filter _),
    (hr.filter _).join (h := right.symm) (restrict_only D V), ?_, ?_⟩
  · rw [join_cost, join_cost, join_cost]
    have a : first.cost + rest.cost = A.cost := split_cost A P
    have b : mid.cost + last.cost = rest.cost := split_cost rest Q
    change _ = (U.restrict D).cost + (V.restrict D).cost + (A.cost + B.cost)
    omega
  intro s
  have exchange : ∀ x, B.act (rest.act x) = rest.act (B.act x) :=
    commute (fun _ _ _ u v => no_cross u.1 v) (fun _ _ _ u v => no_cross u v.1)
  rw [join_act, join_act, join_act]
  rw [split_act (extra h) P, exchange, split_act rest Q]

private theorem diff_cost (U V : Layer W) : (U.diff V).cost ≤ U.cost :=
  Finset.card_le_card fun _ e => mem_edges.mpr (mem_edges.mp e).1

/-- The inequality uses addition to avoid truncated subtraction. -/
theorem four_to_five_cost (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    relayCount D L U V R ≤ borrowedCount D ∧
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧
      (L.restrict D).cost + X.cost + Y.cost + Z.cost + (R.restrict D).cost +
        3 * relayCount D L U V R ≤ L.cost + U.cost + V.cost + R.cost ∧
      ∀ s, run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  rw [← trim L U V R] at f g ⊢
  have p := protect f g
  have h := p.shape (diff_reduced U V)
  have k := p.rev.shape (diff_reduced V U)
  rw [relayCount_eq h k]
  obtain ⟨width,budget⟩ := relay_budget h k
  obtain ⟨X,Y,Z,x,y,z,c,sch⟩ := schedule_cost h k
  refine ⟨width,X,Y,Z,x,y,z,?_,?_⟩
  · have u := diff_cost U V
    have v := diff_cost V U
    omega
  intro s
  rw [project h k f g, sch]

private theorem zero_act (e : L.cost = 0) (s : State W) : L.act s = s := by
  funext j
  apply keep
  rintro ⟨i,g⟩
  have pos : 0 < L.cost := Finset.card_pos.mpr ⟨(i,j), mem_edges.mpr g⟩
  omega

/-- If no four data matchings suffice, at least one relay survives trimming. -/
theorem relayCount_pos (f : Restores D (run L U V R)) (g : Independent D (run L U V R))
    (sep : ¬∃ A B C E : Layer W, Only D A ∧ Only D B ∧ Only D C ∧ Only D E ∧
      ∀ s, run L U V R s = run A B C E s) : 0 < relayCount D L U V R := by
  rw [← trim L U V R] at f g sep
  have p := protect f g
  have h := p.shape (diff_reduced U V)
  have k := p.rev.shape (diff_reduced V U)
  rw [relayCount_eq h k]
  by_contra hn
  have a : (extra h).cost = 0 := by omega
  have b : (extra k).cost = 0 := by omega
  apply sep
  refine ⟨_,_,_,_,restrict_only D L,restrict_only D (U.diff V),
    restrict_only D (V.diff U),restrict_only D R,?_⟩
  intro s
  rw [project h k f g, zero_act a, zero_act b]
  rfl

end
end Q1Grover.Borrowed
