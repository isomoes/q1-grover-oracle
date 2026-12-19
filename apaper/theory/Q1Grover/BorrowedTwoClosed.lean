import Q1Grover.BorrowedTwoClosedBase

/-! A common partner pair with no outer exits would isolate a six-wire form. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B M : Layer W}

namespace ClosedPart

private theorem capacitySix {K : W → Prop} (six : dataCount K = 6) (m : Only K M) :
    M.cost ≤ 3 := by
  have sub : busy M ⊆ Finset.univ.filter K := by
    intro i hi
    obtain ⟨j,g⟩ := linked (mem_busy.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      g.elim (fun a => (m a).1) (fun a => (m a).2)⟩
  have le := Finset.card_le_card sub
  rw [busy_card] at le
  unfold dataCount at six
  omega

/-- On six closed wires, a replacement with fewer than two relays costs
at most 12 + 4. Thus global optimality already implies local `Best`. -/
theorem exclude {K : W → Prop} (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) (sub : ∀ i, K i → D i) (six : dataCount K = 6)
    (a : Only K A) (b : Only K B)
    (cl : ClosedOn K L) (cu : ClosedOn K U) (cv : ClosedOn K V) (cr : ClosedOn K R)
    (cost : 8 ≤ (L.restrict K).cost + (U.restrict K).cost +
      (V.restrict K).cost + (R.restrict K).cost) : False := by
  have localForm := inside f a b
  obtain ⟨X,x,el⟩ := split cl f.l
  obtain ⟨Y,y,eu⟩ := split cu f.u
  obtain ⟨Z,z,ev⟩ := split cv f.v
  obtain ⟨T,t,er⟩ := split cr f.r
  have best : Best K (L.restrict K) (U.restrict K) (V.restrict K) (R.restrict K) A B := by
    intro P Q S H E F alt eq
    by_contra less
    apply less
    apply o (extendForm alt x y z t sub)
    · funext s
      rw [el,eu,ev,er,extendAction localForm x y z t,extendAction alt x y z t,eq]
    rw [el,eu,ev,er]
    simp only [cost_join]
    have lp := capacitySix six alt.l
    have lq := capacitySix six alt.u
    have ls := capacitySix six alt.v
    have lh := capacitySix six alt.r
    omega
  have := best.six localForm six
  omega

noncomputable def core (U A B : Layer W) := ports A B ∪ mandatory U A B

theorem core_rev (same : partners U A B = partners V B A) :
    core U A B = core V B A := by
  unfold core mandatory
  rw [same,Finset.union_left_comm]

theorem size (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) : (core U A B).card = 6 := by
  have dis : Disjoint (ports A B) (mandatory U A B) := by
    apply Finset.disjoint_left.mpr
    intro i h k
    exact mem_busy.mp (Finset.mem_inter.mp (mandatory_busy o f k)).1 (front_idle f i h).1
  rw [core,Finset.card_union_of_disjoint dis,ports_card f,mandatory_card o f two,two]

theorem data (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    ∀ i ∈ core U A B, D i := by
  intro i hi
  have active {N : Layer W} (m : Only D N) (h : i ∈ busy N) : D i := by
    obtain ⟨_,g⟩ := linked (mem_busy.mp h)
    exact g.elim (fun a => (m a).1) (fun a => (m a).2)
  rcases Finset.mem_union.mp hi with h|h
  · exact active f.u (port_busy o f h)
  exact active f.l (Finset.mem_inter.mp (mandatory_busy o f h)).1

theorem outer (f : Form D L U V R A B) (l : (exits L U A B).card = 0) :
    ClosedOn (fun i => i ∈ core U A B) L := by
  intro i j hi g
  rcases Finset.mem_union.mp hi with h|h
  · exact (g.active (front_idle f i h).1).elim
  apply Finset.mem_union_right
  by_contra miss
  have hj : j ∈ exits L U A B :=
    Finset.mem_sdiff.mpr ⟨mem_neighbours.mpr ⟨i,h,g⟩,miss⟩
  exact (Finset.card_pos.mpr ⟨j,hj⟩).ne' l

theorem inner (f : Form D L U V R A B) :
    ClosedOn (fun i => i ∈ core U A B) U := by
  intro i j hi g
  rcases Finset.mem_union.mp hi with h|h
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_neighbours.mpr ⟨i,h,g⟩))
  rcases Finset.mem_union.mp h with h|h
  · exact (g.active (front_idle f.rev i h).2).elim
  obtain ⟨k,hk,t⟩ := mem_neighbours.mp h
  exact Finset.mem_union_left _ ((t.symm.unique g) ▸ hk)

theorem minCost {S K : Finset W} (four : S.card = 4) (sub : S ⊆ K)
    (act : S ⊆ busy M) (c : ClosedOn (fun i => i ∈ K) M) :
    2 ≤ (M.restrict fun i => i ∈ K).cost := by
  have inc : S ⊆ busy (M.restrict fun i => i ∈ K) := by
    intro i hi
    obtain ⟨j,g⟩ := linked (mem_busy.mp (act hi))
    have a := sub hi
    have b := c a g
    have h : Link (M.restrict fun i => i ∈ K) i j :=
      g.imp (fun t => ⟨t,a,b⟩) (fun t => ⟨t,b,a⟩)
    exact mem_busy.mpr h.active
  have le := Finset.card_le_card inc
  rw [four,busy_card] at le
  omega

end ClosedPart

open ClosedPart

theorem closed (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (same : partners U A B = partners V B A)
    (l : (exits L U A B).card = 0) (r : (exits R V B A).card = 0) : False := by
  let K := core U A B
  have rev : K = core V B A := core_rev same
  have six : dataCount (fun i => i ∈ K) = 6 := by
    simpa [dataCount,K] using size o f two
  have a : Only (fun i => i ∈ K) A := by
    intro i j g
    exact ⟨Finset.mem_union_left _ (mem_ports.mpr (.inl ⟨_,g⟩)),
      Finset.mem_union_right _ (Finset.mem_union_left _ (mem_ports.mpr (.inr ⟨_,g⟩)))⟩
  have b : Only (fun i => i ∈ K) B := by
    intro i j g
    exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (mem_ports.mpr (.inl ⟨_,g⟩))),
      Finset.mem_union_left _ (mem_ports.mpr (.inr ⟨_,g⟩))⟩
  have cl : ClosedOn (fun i => i ∈ K) L := outer f l
  have cu : ClosedOn (fun i => i ∈ K) U := inner f
  have cv : ClosedOn (fun i => i ∈ K) V := by rw [rev]; exact inner f.rev
  have cr : ClosedOn (fun i => i ∈ K) R := by rw [rev]; exact outer f.rev r
  apply exclude o f two (ClosedPart.data o f) six a b cl cu cv cr
  have h : mandatory U A B ⊆ K := Finset.subset_union_right
  have k : mandatory V B A ⊆ K := by rw [rev]; exact Finset.subset_union_right
  have left := mandatory_busy o f
  have right := mandatory_busy o.rev f.rev
  have dl := mandatory_card o f two
  have dr := mandatory_card o.rev f.rev (by omega)
  have ml := minCost dl h (left.trans Finset.inter_subset_left) cl
  have mv := minCost dl h (left.trans Finset.inter_subset_right) cv
  have mr := minCost dr k (right.trans Finset.inter_subset_left) cr
  have mu := minCost dr k (right.trans Finset.inter_subset_right) cu
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ml mu) mv) mr

end Q1Grover.Borrowed.Two
