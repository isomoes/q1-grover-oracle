import Q1Grover.BorrowedProbeObservationMask

/-! Recover the two outer profiles and witnesses for every midpoint row. -/

namespace Q1Grover.Borrowed.Probe

open Cut (Mask push push_hit push_keep propagate midpoint)

variable {n : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {a b : Mask W} {i j : Fin n} {w : W}

theorem describe (inj : Function.Injective e) (L : Layer W) :
    ∃ l, Describes e L l := by
  have port (i : Fin n) : ∃ t : Port n, ∀ j,
      (t = .src j ↔ L.gate (e i) (e j)) ∧ (t = .dst j ↔ L.gate (e j) (e i)) := by
    by_cases hs : ∃ k, L.gate (e i) (e k)
    · obtain ⟨k,g⟩ := hs
      refine ⟨.src k,fun j => ⟨⟨?_,fun h => congrArg Port.src (inj (L.out_eq g h))⟩,
        ⟨?_,fun h => (L.separate h g).elim⟩⟩⟩
      · rintro ⟨⟩; exact g
      · intro h; contradiction
    by_cases ht : ∃ k, L.gate (e k) (e i)
    · obtain ⟨k,g⟩ := ht
      refine ⟨.dst k,fun j => ⟨⟨?_,fun h => (L.separate g h).elim⟩,
        ⟨?_,fun h => congrArg Port.dst (inj (L.in_eq g h))⟩⟩⟩
      · intro h; contradiction
      · rintro ⟨⟩; exact g
    exact ⟨.free, fun j => by
      simp [show ¬L.gate (e i) (e j) from fun g => hs ⟨j,g⟩,
        show ¬L.gate (e j) (e i) from fun g => ht ⟨j,g⟩]⟩
  obtain ⟨l,hl⟩ := Classical.axiomOfChoice port
  exact ⟨l,fun i j => (hl i j).1,fun i j => (hl i j).2⟩

def view (e : Fin n → W) (a b : Mask W) : Board n := fun i => (a (e i), b (e i))

/-- A gate internal to the block determines both endpoint rows. -/
theorem endpoints (g : L.gate (e i) (e j)) (a b : Mask W) :
    view e (push L a) (push L.dual b) i = addH (view e a b i) (view e a b j) ∧
    view e (push L a) (push L.dual b) j = addF (view e a b j) (view e a b i) := by
  have d : L.dual.gate (e j) (e i) := g
  simp only [view, addH, addF, push_hit g, push_hit d,
    push_keep (Layer.not_target g), push_keep (Layer.not_target d), and_self]

theorem no_internal (ha : ZeroOutside e a) (none : ∀ k, ¬L.gate (e k) (e i)) :
    push L a (e i) = a (e i) := by
  by_cases ht : L.Target (e i)
  · obtain ⟨w,g⟩ := ht
    have hw : ¬inside e w := by
      rintro ⟨k,rfl⟩
      exact none k g
    simp [push_hit g,ha w hw]
  exact push_keep ht a

theorem Describes.rows {l : Profile n} (hl : Describes e L l)
    (ha : ZeroOutside e a) (hb : ZeroOutside e b) :
    after (view e a b) l = view e (push L a) (push L.dual b) := by
  funext i
  rw [after]
  cases eq : l i with
  | src j => exact (endpoints ((hl.src i j).mp eq) a b).1.symm
  | dst j => exact (endpoints ((hl.dst i j).mp eq) a b).2.symm
  | free =>
    have f : ∀ k, ¬L.gate (e k) (e i) := fun k => by rw [← hl.dst,eq]; simp
    have d : ∀ k, ¬L.dual.gate (e k) (e i) := by
      intro k
      change ¬L.gate (e i) (e k)
      rw [← hl.src,eq]; simp
    exact Prod.ext (no_internal ha f).symm (no_internal hb d).symm

/-- Outside the block a nonzero first-step mask identifies the sending
gate. Its control still carries that same mask. -/
theorem sender (ha : ZeroOutside e a) (hw : ¬inside e w) (nz : push L a w ≠ 0) :
    ∃ i, L.gate (e i) w ∧ push L a w = push L a (e i) := by
  by_cases ht : L.Target w
  · obtain ⟨v,g⟩ := ht
    by_cases hv : inside e v
    · obtain ⟨i,rfl⟩ := hv
      exact ⟨i,g,by simp [push_hit g,ha w hw,push_keep (Layer.not_target g)]⟩
    exact (nz (by simp [push_hit g,ha w hw,ha v hv])).elim
  exact (nz ((push_keep ht _).trans (ha w hw))).elim

theorem path_two (L U : Layer W) (ha : ZeroOutside e a) (hb : ZeroOutside e b) (j : Fin n) :
    Path e L U (view e (push L a) (push L.dual b))
      (view e (push U (push L a)) (push U.dual (push L.dual b))) j := by
  by_cases ht : U.Target (e j)
  · obtain ⟨w,g⟩ := ht
    by_cases hw : inside e w
    · obtain ⟨i,rfl⟩ := hw
      obtain ⟨src,dst⟩ := endpoints g (push L a) (push L.dual b)
      exact .inr ⟨i,.inl ⟨dst,.inr ⟨g,src⟩⟩⟩
    have keep := push_keep (show ¬U.dual.Target (e j) from Layer.not_source g)
    by_cases hz : push L a w = 0
    · left; simp [view,push_hit g,keep,hz]
    obtain ⟨i,f,eq⟩ := sender ha hw hz
    refine .inr ⟨i,.inl ⟨?_,.inl ⟨w,hw,f,g⟩⟩⟩
    simp only [view,addF,push_hit g,keep,eq]
  by_cases hd : U.dual.Target (e j)
  · obtain ⟨w,g⟩ := hd
    by_cases hw : inside e w
    · obtain ⟨i,rfl⟩ := hw
      obtain ⟨src,dst⟩ := endpoints (show U.gate (e j) (e i) from g)
        (push L a) (push L.dual b)
      exact .inr ⟨i,.inr ⟨src,.inr ⟨g,dst⟩⟩⟩
    by_cases hz : push L.dual b w = 0
    · left; simp [view,push_hit g,push_keep ht,hz]
    obtain ⟨i,f,eq⟩ := sender hb hw hz
    refine .inr ⟨i,.inr ⟨?_,.inl ⟨w,hw,g,f⟩⟩⟩
    simp only [view,addH,push_hit g,push_keep ht,eq]
  left
  simp only [view,push_keep ht,push_keep hd]

theorem observe {F : State (Fin n) → State (Fin n)} {m d : Fin n → Nat}
    (model : Table.Model F m d) (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t)) :
    Observation (finish m d) e L U V R := by
  obtain ⟨a,ha,ea⟩ := seed inj
  obtain ⟨hb,eb,hc,ec⟩ := output_masks model inj h pres ha ea
  have first : start = view e a a :=
    funext fun i => Prod.ext (congrFun ea i).symm (congrFun ea i).symm
  have last : finish m d = view e (propagate L U V R a)
      (propagate L.dual U.dual V.dual R.dual a) :=
    funext fun i => Prod.ext (congrFun eb i).symm (congrFun ec i).symm
  obtain ⟨l,hl⟩ := describe inj L
  obtain ⟨r,hr⟩ := describe inj R
  refine ⟨l,r,view e (push U (push L a)) (push U.dual (push L.dual a)),hl,hr,?_,?_⟩
  · rw [first,hl.rows ha ha]
    exact path_two L U ha ha
  rw [last,hr.rows hb hc]
  intro j
  simpa only [midpoint] using path_two R V hb hc j

end Q1Grover.Borrowed.Probe
