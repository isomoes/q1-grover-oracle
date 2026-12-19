import Q1Grover.BorrowedObservationMask

/-! Local constraints on the two masks after two matchings. -/

namespace Q1Grover.Borrowed.Cut

open BorrowedExample (induced dataWires layers layer_count)

variable {W : Type} {e : Index → W} {L U : Layer W} {l : Gates}
  {x y : Mask W} {w : W}

def board (e : Index → W) (x y : Mask W) : Board := fun j => (x (e j), y (e j))

noncomputable def localStep (inj : Function.Injective e) (L : Layer W)
    (x y : Mask W) : Board := fun j =>
  (push (induced inj L) (x ∘ e) j, push (induced inj L.dual) (y ∘ e) j)

theorem Inside.local_eq (h : Inside e L l) (inj : Function.Injective e)
    (m : l ∈ layers) (x y : Mask W) :
    evolve (board e x y) l = localStep inj L x y := by
  funext j
  rw [evolve, h.step_eq inj (layer_count.2.2 _ m), h.dual.step_eq inj (matching_swap _ m)]
  rfl

theorem Inside.outer (h : Inside e L l) (inj : Function.Injective e)
    (m : l ∈ layers) (hx : Supported e x) (hy : Supported e y) :
    evolve (board e x y) l = board e (push L x) (push L.dual y) := by
  rw [h.local_eq inj m]
  exact funext fun j => Prod.ext (congrFun (push_inside inj L hx) j).symm
    (congrFun (push_inside inj L.dual hy) j).symm

/-- A nonzero exterior mask came from a unique block control. Both
components on that control are unchanged: its partner started at zero. -/
theorem exterior (hx : Supported e x) (hy : Supported e y)
    (hw : ¬dataWires e w) (nz : push L x w ≠ 0) :
    ∃ i, L.gate (e i) w ∧ push L x w = x (e i) ∧
      push L x (e i) = x (e i) ∧ push L.dual y (e i) = y (e i) := by
  by_cases ht : L.Target w
  · obtain ⟨a,g⟩ := ht
    by_cases ha : dataWires e a
    · obtain ⟨i,rfl⟩ := ha
      refine ⟨i,g,?_,push_keep (Layer.not_target g) _,?_⟩
      · simp [push_hit g, hx w hw]
      simp [push_hit (show L.dual.gate w (e i) from g), hy w hw]
    exact (nz (by simp [push_hit g, hx w hw, hx a ha])).elim
  exact (nz ((push_keep ht _).trans (hx w hw))).elim

theorem contribution {j : Index} (hx : Supported e x) (hy : Supported e y)
    (g : U.gate w (e j)) (nz : push L x w ≠ 0) :
    ∃ i, (i ≠ j ∨ (push L x (e i) = x (e i) ∧ push L.dual y (e i) = y (e i))) ∧
      push L x w = push L x (e i) := by
  by_cases hw : dataWires e w
  · obtain ⟨i,rfl⟩ := hw
    exact ⟨i,.inl fun eq => Layer.ne g (congrArg e eq),rfl⟩
  obtain ⟨i,_,eq,a,b⟩ := exterior hx hy hw nz
  exact ⟨i,.inr ⟨a,b⟩,eq.trans a.symm⟩

theorem reach_two (L U : Layer W) (hx : Supported e x) (hy : Supported e y) (j : Index) :
    Reach (board e x y) (board e (push L x) (push L.dual y)) j
      (board e (push U (push L x)) (push U.dual (push L.dual y)) j) := by
  by_cases ht : U.Target (e j)
  · obtain ⟨w,g⟩ := ht
    have keep := push_keep (show ¬U.dual.Target (e j) from Layer.not_source g)
    by_cases hz : push L x w = 0
    · left; simp [board, push_hit g, keep, hz]
    obtain ⟨i,hi,eq⟩ := contribution hx hy g hz
    right
    refine ⟨i,hi.imp_right (fun h => Prod.ext h.1 h.2),.inl ?_⟩
    simp only [board, primal, push_hit g, keep, eq]
  by_cases hd : U.dual.Target (e j)
  · obtain ⟨w,g⟩ := hd
    by_cases hz : push L.dual y w = 0
    · left; simp [board, push_hit g, push_keep ht, hz]
    obtain ⟨i,hi,eq⟩ := contribution hy hx g hz
    right
    refine ⟨i,hi.imp_right (fun h => Prod.ext h.2 h.1),.inr ?_⟩
    simp only [board, dual, push_hit g, push_keep ht, eq]
  left
  simp only [board, push_keep ht, push_keep hd]

theorem push_deviation (inj : Function.Injective e) (U : Layer W) (x : Mask W) (j : Index)
    (diff : push U x (e j) ≠ push (induced inj U) (x ∘ e) j) :
    ∃ w, ¬dataWires e w ∧ x w ≠ 0 ∧
      push U x (e j) = push (induced inj U) (x ∘ e) j ^^^ x w := by
  have no : ¬(induced inj U).Target j := by
    rintro ⟨i,g⟩
    apply diff
    rw [push_hit g, push_hit (show U.gate (e i) (e j) from g)]
    rfl
  rw [push_keep no] at diff ⊢
  by_cases ht : U.Target (e j)
  · obtain ⟨w,g⟩ := ht
    refine ⟨w,?_,?_,push_hit g _⟩
    · rintro ⟨i,rfl⟩
      exact no ⟨i,g⟩
    intro hz
    exact diff (by simp [push_hit g,hz])
  exact (diff (push_keep ht x)).elim

theorem weak_two (inj : Function.Injective e) (send : NoSend e L) (U : Layer W)
    (hx : Supported e x) (hy : Supported e y) :
    ∃ u ∈ layers, ∀ j, Weak (board e x y) (board e (push L x) (push L.dual y)) u j
      (board e (push U (push L x)) (push U.dual (push L.dual y)) j) := by
  obtain ⟨u,m,h⟩ := inside_exists inj U
  have clean : Supported e (push L x) := by
    intro w hw
    by_contra nz
    obtain ⟨i,g,_⟩ := exterior hx hy hw nz
    exact hw (send i w g)
  refine ⟨u,m,fun j => ?_⟩
  unfold Weak
  rw [h.local_eq inj m]
  have fst := congrFun (push_inside inj U clean) j
  by_cases eq : push U.dual (push L.dual y) (e j) =
      push (induced inj U.dual) (push L.dual y ∘ e) j
  · exact .inl (Prod.ext fst eq)
  obtain ⟨w,hw,nz,add⟩ := push_deviation inj _ _ _ eq
  obtain ⟨i,_,val,b,a⟩ := exterior hy hx hw nz
  rw [val] at add
  exact .inr ⟨i,Prod.ext a b,Prod.ext fst add⟩

end Q1Grover.Borrowed.Cut
