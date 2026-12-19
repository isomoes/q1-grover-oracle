import Q1Grover.BorrowedOneOverlap

/-! Coverage with one indispensable relay under a fixed gate cap. -/
namespace Q1Grover.Borrowed
open Width Layer GateBound Ambient Classical

namespace One
variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

private theorem reverse
    (no : Block D (L.cost + U.cost + V.cost + R.cost + 4) (full L U V R A B)) :
    Block D (R.cost + V.cost + U.cost + L.cost + 4) (full R V U L B A) := by
  intro X Y Z T l u v r c eq
  apply no r v u l (by omega)
  intro s
  have h := eq (full L U V R A B s)
  simpa only [full,run,inv] using congrArg (run T Z Y X) h.symm

private theorem count (m : Tight D L U V R A B) (f : Form D L U V R A B)
    (one : A.cost + B.cost = 1)
    (no : Block D (L.cost + U.cost + V.cost + R.cost + 4) (full L U V R A B))
    (active : ∀ t, D t → ¬(L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t ∧ A.Idle t ∧ B.Idle t)) :
    dataCount D + 10 ≤ 2 * (L.cost + U.cost + V.cost + R.cost) := by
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
  have both : 2 ≤ (busy U ∩ busy V).card ∧
      4 ≤ (busy L ∩ (busy U ∪ busy V)).card ∧
      4 ≤ (busy R ∩ (busy U ∪ busy V)).card := by
    by_cases pos : 0 < A.cost
    · exact overlaps m f one pos no
    obtain ⟨uv,r,l⟩ := overlaps m.rev f.rev (by omega) (by omega) (reverse no)
    rw [Finset.inter_comm] at uv
    rw [Finset.union_comm] at r l
    exact ⟨uv,l,r⟩
  obtain ⟨uv,l,r⟩ := both
  have rr := r.trans (Finset.card_le_card (show busy R ∩ (busy U ∪ busy V) ⊆
      busy R ∩ (busy L ∪ (busy U ∪ busy V)) from fun _ i =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp i).1,
          Finset.mem_union_right _ (Finset.mem_inter.mp i).2⟩))
  have a := Finset.card_union_add_card_inter (busy U) (busy V)
  have b := Finset.card_union_add_card_inter (busy L) (busy U ∪ busy V)
  have c := Finset.card_union_add_card_inter (busy R) (busy L ∪ (busy U ∪ busy V))
  simp only [busy_card] at a b c
  have d := Finset.card_le_card sub
  unfold dataCount
  omega

private theorem unused (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R) :
    (usedBorrowed D L U V R).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨out,busy⟩ := (Finset.mem_filter.mp ht).2
  have idle {M : Layer W} (h : Only D M) : M.Idle t :=
    ⟨fun ⟨_,g⟩ => out (h g).1,fun ⟨_,g⟩ => out (h g).2⟩
  exact busy ⟨idle l,idle u,idle v,idle r⟩

end One

theorem Ambient.FourCost.one_lower {n g : Nat} {F : State (Fin n) → State (Fin n)}
    (h : FourCost F 1 g) (no : ¬FourCost F 0 g) : n + 18 ≤ 2*g := by
  obtain ⟨L,U,V,R,act,cost⟩ := h
  obtain ⟨rest,ind,eq,_⟩ := contract act
  have wires : borrowedCount (@data n 1) = 1 := by
    have h : dataCount (@data n 1) + borrowedCount (@data n 1) = Fintype.card (Fin n ⊕ Fin 1) :=
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) data).trans Finset.card_univ
    rw [count_data,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have lower {X Y Z T : Layer (Fin n ⊕ Fin 1)} (same : run X Y Z T = run L U V R)
      (c : X.cost + Y.cost + Z.cost + T.cost ≤ g) :
      1 ≤ (usedBorrowed data X Y Z T).card := by
    by_contra bad
    exact no (pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
      (same.symm ▸ rest) (by rw [same]; exact eq) c (by omega))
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
  have bound := One.count m f size (by
    intro X Y Z T l u v r cap same'
    have low := lower ((funext same').symm.trans action) (by omega)
    rw [One.unused l u v r] at low
    omega) (by
    intro t ht idle
    obtain ⟨X,Y,Z,T,a,w,b⟩ := idle_reduce_cost f ht idle width e.capacity
    have := lower ((funext a).trans action) (b.trans_le c)
    omega)
  rw [count_data] at bound
  omega

end Q1Grover.Borrowed
