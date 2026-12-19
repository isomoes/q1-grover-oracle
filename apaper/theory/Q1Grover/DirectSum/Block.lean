import Q1Grover.DirectSum.Assignment
import Q1Grover.BorrowedDual
import Q1Grover.BorrowedAmbient

/-! Restriction to one block in an arbitrary environment. The circuit
may use any crossed edges. Its final action must be block diagonal. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer Ambient Classical
noncomputable section
variable {I W : Type} {F : State I → State I} {H : State W → State W}
  {e : I → W} {C : W → Prop} {L U V R : Layer W}

def Core (F : State I → State I) := ∀ i, ¬Fixed F i

theorem Core.not_fixed (cf : Core F) (inj : Function.Injective e)
    (eq : ∀ s, H s ∘ e = F (s ∘ e)) (i : I) : ¬Fixed H (e i) := by
  intro hi
  apply cf i
  constructor
  · intro s
    let t := Function.extend e s (fun _ => false)
    have ext : t ∘ e = s := funext (inj.extend_apply s (fun _ => false))
    have a := eq t
    rw [ext] at a
    exact (congrFun a i).symm.trans ((hi.1 t).trans (congrFun ext i))
  have p : pulse (e i) ∘ e = pulse i := by funext j; simp [pulse,inj.eq_iff]
  have a := eq (pulse (e i))
  rw [hi.2,p] at a
  exact a.symm

theorem run_add (L U V R : Layer W) (x y : State W) :
    run L U V R (addBits x y) = addBits (run L U V R x) (run L U V R y) := by
  simp only [run,act_addBits]

theorem split_of_action (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (pres : ∀ t, Clean (Set.range e) t → Clean (Set.range e) (run L U V R t)) :
    Split (Set.range e) (run L U V R) := by
  constructor
  · rintro s t hs _ ⟨i,rfl⟩
    have same : s ∘ e = t ∘ e := funext fun j => hs _ ⟨j,rfl⟩
    exact congrFun ((eq s).trans ((congrArg F same).trans (eq t).symm)) i
  intro s t hs i hi
  have inC : Clean (Set.range e) (addBits s t) := by
    intro j hj
    simp [addBits,hs j hj]
  have a := pres _ inC i hi
  rw [run_add] at a
  simpa [addBits] using a

/-- All differences on the allocated coordinates are linear combinations
of fixed columns. Only the set of differences needs to be finite. -/
private theorem fixed_support (A : Finset W) (x : State W)
    (support : ∀ w, x w = true → w ∈ A)
    (fix : ∀ w ∈ A, Fixed (run L U V R) w) : run L U V R x = x := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have eq : x = fun _ => false :=
      funext fun w => Bool.eq_false_iff.mpr fun hw => Finset.notMem_empty w (support w hw)
    simp [eq,run]
  | @insert i A _ ih =>
    have rem : ∀ w ∈ A, Fixed (run L U V R) w :=
      fun w hw => fix w (Finset.mem_insert_of_mem hw)
    cases hi : x i
    · apply ih x _ rem
      intro w hw
      exact (Finset.mem_insert.mp (support _ hw)).resolve_left (by
        intro eq; subst w; exact Bool.false_ne_true (hi.symm.trans hw))
    have hit : ∀ w, addBits x (pulse i) w = true → w ∈ A := by
      intro w hw
      by_cases eq : i = w
      · subst w; simp [addBits,hi] at hw
      have live : x w = true := by simpa [addBits,pulse_ne eq] using hw
      exact (Finset.mem_insert.mp (support _ live)).resolve_left (Ne.symm eq)
    have eq := ih _ hit rem
    rw [run_add,(fix i (Finset.mem_insert_self _ _)).2] at eq
    funext w
    have a := congrFun eq w
    exact (by decide : ∀ u v y : Bool, (u ^^ y) = (v ^^ y) → u = v) _ _ _ a

theorem Split.grow (h : Split C (run L U V R)) (A : Finset W)
    (all : ∀ i, i ∈ A ↔ Assigned C L U V R i) :
    Split (enlarge C L U V R) (run L U V R) := by
  constructor
  · intro s t same i hi
    rcases hi with ci|a
    · exact h.left (fun j cj => same j (.inl cj)) i ci
    rw [a.1.1,a.1.1,same i (.inr a)]
  intro s t same i hi
  let x : State W := fun w => if w ∈ A then s w ^^ t w else false
  have supp : ∀ w, x w = true → w ∈ A := by
    intro w live
    by_contra n
    simp [x,n] at live
  have fix := fixed_support A x supp (L := L) (U := U) (V := V) (R := R)
    (fun w hw => ((all w).mp hw).1)
  have agree : Agree (other C) (addBits s x) t := by
    intro j hj
    by_cases mem : j ∈ A
    · simp [x,addBits,mem]
    have out : ¬enlarge C L U V R j := fun q => mem ((all j).mpr (q.resolve_left hj))
    simp [x,addBits,mem,same j out]
  have out : i ∉ A := fun q => hi (.inr ((all i).mp q))
  have a := h.right agree i (fun ci => hi (.inl ci))
  rw [run_add,fix] at a
  simpa [addBits,x,out] using a

variable [Fintype W]

def pool (C : W → Prop) (L U V R : Layer W) :=
  Finset.univ.filter (Assigned C L U V R)

theorem mem_pool {i : W} :
    i ∈ pool C L U V R ↔ Assigned C L U V R i := by simp [pool]

omit [Fintype W] in
private theorem idle {A : Layer W} (only : Only C A) {w} (outside : ¬C w) : A.Idle w :=
  ⟨fun ⟨_,f⟩ => outside (only f).1,fun ⟨_,f⟩ => outside (only f).2⟩

variable [Fintype I]

/-- A local four-slot implementation with the actual assigned identity
positions counted, and the charge bounded by a specified subset of gates. -/
theorem restrict_block (inj : Function.Injective e)
    (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (split : Split (Set.range e) (run L U V R)) (red : Reduced U V) :
    let C := Set.range e
    let D := enlarge C L U V R
    ∃ g, FourCost F (pool C L U V R).card g ∧
      2*g ≤ charge D L U V R + inner D L U V R := by
  intro C D
  have ex : Split D (run L U V R) := split.grow (pool C L U V R) (fun _ => mem_pool)
  obtain ⟨a,b⟩ := sides ex red
  refine ⟨a.cost b,?_,a.bound b⟩
  have same := a.realizes b ex.left
  have ol := restrict_only D L
  have ou := a.slot_only b
  have ov := b.slot_only a
  have or' := restrict_only D R
  apply pack_cost inj (D := C) (fun _ => Iff.rfl) (L := L.restrict D)
    (U := a.slot b) (V := b.slot a) (R := R.restrict D) _ _ le_rfl
  · apply Finset.card_le_card
    intro w hw
    obtain ⟨nc,used⟩ := (Finset.mem_filter.mp hw).2
    apply mem_pool.mpr
    by_contra n
    have out : ¬D w := fun dw => n (dw.resolve_left nc)
    exact used ⟨idle ol out,idle ou out,idle ov out,idle or' out⟩
  · intro s w nc
    by_cases dw : D w
    · exact (same s w dw).symm.trans ((dw.resolve_left nc).1.1 s)
    rw [run,or'.outside dw,ov.outside dw,ou.outside dw,ol.outside dw]
  intro s
  funext i
  exact (same s (e i) (.inl ⟨i,rfl⟩)).symm.trans (congrFun (eq s) i)

end
end Q1Grover.Borrowed.DirectSum
