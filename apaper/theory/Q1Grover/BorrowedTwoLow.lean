import Q1Grover.BorrowedTwoOutside

/-! At a shared pair of partners, one exit forces two positions at the
first layer and at least one further contact amongst the other layers. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Classical Width.Six

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {i j t : W}

theorem outside_contact (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) (same : partners U A B = partners V B A)
    (a : t ∈ exits L U A B) :
    3 ≤ (busy U ∩ busy V).card ∨ 5 ≤ (busy R ∩ (busy U ∪ busy V)).card := by
  by_contra bad
  rw [not_or] at bad
  have mid := Finset.eq_of_subset_of_card_le (partners_sub o f)
    (by rw [partners_card o f,two]; omega)
  have sub : mandatory V B A ⊆ busy R ∩ (busy U ∪ busy V) := by
    intro z hz
    obtain ⟨r,u⟩ := Finset.mem_inter.mp (mandatory_busy o.rev f.rev hz)
    exact Finset.mem_inter.mpr ⟨r,Finset.mem_union_left _ u⟩
  have last := Finset.eq_of_subset_of_card_le sub
    (by rw [mandatory_card o.rev f.rev (by omega)]; omega)
  have right {j} (b : Outside U A B j) (h : j ∈ busy U ∪ busy V) : R.Idle j := by
    by_contra r
    apply (b.rev same).2
    rw [last]
    exact Finset.mem_inter.mpr ⟨mem_busy.mpr r,h⟩
  have both {j} (b : Outside U A B j) (u : ¬U.Idle j) (v : ¬V.Idle j) : False := by
    apply b.2
    apply Finset.mem_union_right
    rw [mid]
    exact Finset.mem_inter.mpr ⟨mem_busy.mpr u,mem_busy.mpr v⟩
  have out := exit_outside f a
  have busy_t := (Finset.mem_inter.mp (exit_busy o f a)).2
  have rt := right out busy_t
  rcases Finset.mem_union.mp busy_t with u|v
  · obtain ⟨j,g⟩ := linked (mem_busy.mp u)
    have b := out.follow f g
    exact blocked_U o f a g (byContradiction (both out g.active))
      (byContradiction (both b g.symm.active)) rt
      (right b (Finset.mem_union_left _ (mem_busy.mpr g.symm.active)))
  obtain ⟨j,g⟩ := linked (mem_busy.mp v)
  have b := ((out.rev same).follow f.rev g).rev same.symm
  exact blocked_V o f same a g (byContradiction fun h => both out h g.active) rt
    (right b (Finset.mem_union_right _ (mem_busy.mpr g.symm.active)))

theorem side_right (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) :
    4 + (exits R V B A).card ≤ (busy R ∩ (busy U ∪ busy V)).card := by
  rw [Finset.union_comm (busy U)]
  exact side_card o.rev f.rev (by omega)

theorem right_weaken (L U V R : Layer W) :
    (busy R ∩ (busy U ∪ busy V)).card ≤ (busy R ∩ (busy L ∪ (busy U ∪ busy V))).card := by
  apply Finset.card_le_card
  intro i h
  obtain ⟨a,b⟩ := Finset.mem_inter.mp h
  exact Finset.mem_inter.mpr ⟨a,Finset.mem_union_right _ b⟩

theorem open_side (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (same : partners U A B = partners V B A)
    (nonempty : 0 < (exits L U A B).card) : Overlap L U V R 13 := by
  obtain ⟨t,a⟩ := Finset.card_pos.mp nonempty
  obtain ⟨c,eq⟩ := exits_even o f two
  have h := side_card o f two
  have r := side_right o f two
  have le := right_weaken L U V R
  have l := Finset.card_le_card (partners_sub o f)
  rw [partners_card o f] at l
  have b := outside_contact o f two same a
  unfold Overlap
  omega

end Q1Grover.Borrowed.Two
