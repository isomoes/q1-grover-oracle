import Q1Grover.BorrowedBudgets

/-! Data coverage at minimum positive borrowed width under a fixed gate cap. -/
namespace Q1Grover.Borrowed
open Width Layer GateBound Ambient Classical

namespace Coverage
variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

/-- The partners of the front ports are distinct and busy in three layers. -/
private theorem partners (m : Tight D L U V R A B) (f : Form D L U V R A B) :
    A.cost + B.cost ≤ (busy L ∩ (busy U ∩ busy V)).card := by
  let P := busy L ∩ (busy U ∩ busy V)
  have ex (i : ports A B) : ∃ p : P, U.gate i.val p.val ∨ U.gate p.val i.val := by
    rcases mem_ports.mp i.property with ⟨_,a⟩|⟨_,b⟩
    · obtain ⟨p,u⟩ := Minimal.occupiedA m.minimal f a
      exact ⟨⟨p,Finset.mem_inter.mpr ⟨mem_busy.mpr (m.partnerA f a u),Finset.mem_inter.mpr
        ⟨mem_busy.mpr fun h => h.2 ⟨_,u⟩,mem_busy.mpr (m.partnerAV f a u)⟩⟩⟩,.inl u⟩
    obtain ⟨p,u⟩ := Minimal.occupiedB m.minimal f b
    exact ⟨⟨p,Finset.mem_inter.mpr ⟨mem_busy.mpr (m.partnerB f b u),Finset.mem_inter.mpr
      ⟨mem_busy.mpr fun h => h.1 ⟨_,u⟩,mem_busy.mpr (m.partnerBV f b u)⟩⟩⟩,.inr u⟩
  obtain ⟨p,h⟩ := axiomOfChoice ex
  rw [← ports_card f]
  apply Finset.card_le_card_of_injective (f := p)
  intro i j eq
  have u := h i
  rw [eq] at u
  apply Subtype.ext
  rcases u with a|a <;> rcases h j with b|b
  · exact U.in_eq a b
  · exact (U.separate a b).elim
  · exact (U.separate b a).elim
  · exact U.out_eq a b

/-- The opposite ports are idle in U, so they contribute a second
disjoint set of k wires shared by L and V. -/
private theorem overlap (m : Tight D L U V R A B) (f : Form D L U V R A B) :
    2 * (A.cost + B.cost) ≤ (busy L ∩ busy V).card := by
  let P := busy L ∩ (busy U ∩ busy V)
  have dis : Disjoint (ports B A) P := by
    apply Finset.disjoint_left.mpr
    intro i y p
    exact mem_busy.mp (Finset.mem_inter.mp (Finset.mem_inter.mp p).2).1 (front_idle f.rev i y).2
  have sub : ports B A ∪ P ⊆ busy L ∩ busy V := by
    intro i hi
    rcases Finset.mem_union.mp hi with y|p
    · rw [Finset.mem_inter,mem_busy,mem_busy]
      rcases mem_ports.mp y with ⟨_,b⟩|⟨_,a⟩
      · exact ⟨m.leftB f b,fun h => h.1 (Minimal.occupiedA (Tight.minimal m.rev) f.rev b)⟩
      exact ⟨m.leftA f a,fun h => h.2 (Minimal.occupiedB (Tight.minimal m.rev) f.rev a)⟩
    obtain ⟨l,t⟩ := Finset.mem_inter.mp p
    exact Finset.mem_inter.mpr ⟨l,(Finset.mem_inter.mp t).2⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,ports_card f.rev] at le
  have h : A.cost + B.cost ≤ P.card := partners m f
  omega

private theorem count (m : Tight D L U V R A B) (f : Form D L U V R A B)
    (active : ∀ t, D t → ¬(L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t ∧ A.Idle t ∧ B.Idle t)) :
    dataCount D + 5 * (A.cost + B.cost) ≤ 2 * (L.cost + U.cost + V.cost + R.cost) := by
  have sub : Finset.univ.filter D ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)) := by
    intro t ht
    by_contra miss
    simp only [Finset.mem_union,mem_busy,not_or,not_not] at miss
    obtain ⟨r,l,u,v⟩ := miss
    have rev : Minimal D R V U L B A := Tight.minimal m.rev
    exact active t (Finset.mem_filter.mp ht).2 ⟨l,u,v,r,
      ⟨fun ⟨_,a⟩ => u.1 (Minimal.occupiedA m.minimal f a),
       fun ⟨_,a⟩ => v.2 (Minimal.occupiedB rev f.rev a)⟩,
      ⟨fun ⟨_,b⟩ => v.1 (Minimal.occupiedA rev f.rev b),
       fun ⟨_,b⟩ => u.2 (Minimal.occupiedB m.minimal f b)⟩⟩
  have uv := (partners m f).trans (Finset.card_le_card (Finset.inter_subset_right))
  have l := (overlap m f).trans (Finset.card_le_card (show busy L ∩ busy V ⊆
      busy L ∩ (busy U ∪ busy V) from fun _ h => by
        simp only [Finset.mem_inter,Finset.mem_union] at h ⊢; tauto))
  have r := (overlap m.rev f.rev).trans (Finset.card_le_card (show busy R ∩ busy U ⊆
      busy R ∩ (busy L ∪ (busy U ∪ busy V)) from fun _ h => by
        simp only [Finset.mem_inter,Finset.mem_union] at h ⊢; tauto))
  have a := Finset.card_union_add_card_inter (busy U) (busy V)
  have b := Finset.card_union_add_card_inter (busy L) (busy U ∪ busy V)
  have c := Finset.card_union_add_card_inter (busy R) (busy L ∪ (busy U ∪ busy V))
  simp only [busy_card] at a b c
  have d := Finset.card_le_card sub
  unfold dataCount
  omega

end Coverage

theorem Ambient.FourCost.coverage {n k g : Nat} {F : State (Fin n) → State (Fin n)}
    (h : FourCost F k g) (need : ∀ j, FourCost F j g → k ≤ j) (pos : 0 < k) :
    n + 13*k ≤ 2*g := by
  obtain ⟨L,U,V,R,act,cost⟩ := h
  obtain ⟨rest,ind,eq,_⟩ := contract act
  have wires : borrowedCount (@data n k) = k := by
    have h : dataCount (@data n k) + borrowedCount (@data n k) = Fintype.card (Fin n ⊕ Fin k) :=
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) data).trans Finset.card_univ
    rw [count_data,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have lower {X Y Z T : Layer (Fin n ⊕ Fin k)} (same : run X Y Z T = run L U V R)
      (c : X.cost + Y.cost + Z.cost + T.cost ≤ g) :
      k ≤ (usedBorrowed data X Y Z T).card :=
    need _ (pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
      (same.symm ▸ rest) (by rw [same]; exact eq) c le_rfl)
  obtain ⟨A,B,e,same,_,_,le⟩ := Expansion.reexpand_cost rest ind
  have width := lower same (le.trans cost)
  rw [e.width] at width
  have size := le_antisymm (e.capacity.trans_eq wires) width
  have c := le.trans cost
  rw [e.gate_count] at c
  have f := ofExpansion e
  have action := (funext e.correct).symm.trans same
  have m : Tight data (L.restrict data) ((U.diff V).restrict data)
      ((V.diff U).restrict data) (R.restrict data) A B := by
    intro X Y Z T P Q form a sum
    by_contra bad
    let p := form.allocate ((Nat.le_of_not_ge bad).trans e.capacity)
    have b := lower ((funext p.correct).trans (a.symm.trans action))
      (by rw [p.gate_count]; omega)
    rw [p.width] at b
    omega
  have bound := Coverage.count m f (by
    intro t ht idle
    obtain ⟨X,Y,Z,T,a,w,b⟩ := idle_reduce_cost f ht idle (pos.trans_eq size.symm) e.capacity
    have := lower ((funext a).trans action) (b.trans_le c)
    omega)
  rw [count_data] at bound
  omega

end Q1Grover.Borrowed
