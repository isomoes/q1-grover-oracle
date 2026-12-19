import Q1Grover.Penalty.Block
import Q1Grover.BorrowedDual

/-! Both orientations must have a crossing strictly between two crossings
of the opposite orientation. This condition ignores inactive time slots. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open BorrowedExample (dataWires induced induced_act)
open Classical
noncomputable section
variable {W : Type} {D : W → Prop} {e : Fin 5 → W}

def Sandwich (D : W → Prop) (t : List (Layer W)) : Prop :=
  ∃ p q r : List (Layer W), ∃ A B C,
    ∃ u, t = p ++ A :: (q ++ B :: (r ++ C :: u)) ∧
      ¬Closed D A ∧ ¬Closed (fun w => ¬D w) B ∧ ¬Closed D C

private theorem split_bad {t : List (Layer W)} (h : ¬∀ A ∈ t, Closed D A) :
    ∃ p A u, t = p ++ A :: u ∧ ¬Closed D A := by
  push Not at h
  obtain ⟨A,m,b⟩ := h
  obtain ⟨p,u,eq⟩ := List.append_of_mem m
  exact ⟨p,A,u,eq,b⟩

private theorem after_clean {t : List (Layer W)} (h : ∀ A ∈ t, Closed D A)
    (s : State W) : Clean D (eval t s) ↔ Clean D s := by
  induction t generalizing s with
  | nil => rfl
  | cons A t ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [eval,ih b]
    constructor
    · intro hs
      have u := clean_step a hs
      rwa [Layer.inv] at u
    exact clean_step a

private theorem no_feedback (inj : Function.Injective e)
    (p t : List (Layer W)) (s : State W)
    (start : Clean (dataWires e) s ∨ ¬∀ A ∈ p, Closed (dataWires e) A)
    (endClean : Clean (dataWires e) (eval t s))
    (none : ¬Sandwich (dataWires e) (p ++ t)) :
    eval t s ∘ e = eval (t.map (induced inj)) (s ∘ e) := by
  induction t generalizing p s with
  | nil => rfl
  | cons B t ih =>
    have step : B.act s ∘ e = (induced inj B).act (s ∘ e) := by
      by_cases clean : Clean (dataWires e) s
      · rw [← induced_act inj]
        exact funext fun i => B.restrict_agree clean _ ⟨i,rfl⟩
      by_cases tail : ∀ A ∈ t, Closed (dataWires e) A
      · have hc := (after_clean tail (B.act s)).mp endClean
        have back : B.act (B.act s) ∘ e = (induced inj B).act (B.act s ∘ e) := by
          rw [← induced_act inj]
          exact funext fun i => B.restrict_agree hc _ ⟨i,rfl⟩
        rw [Layer.inv] at back
        rw [back,Layer.inv]
      have h : Closed (fun w => ¬dataWires e w) B := by
        by_contra receive
        obtain ⟨x,A,y,rfl,a⟩ := split_bad (start.resolve_left clean)
        obtain ⟨z,C,u,rfl,c⟩ := split_bad tail
        exact none ⟨x,y,z,A,B,C,u,by simp,a,receive,c⟩
      exact project inj [B] s (.inr (by simpa using h))
    rw [List.map_cons,eval,eval,← step]
    apply ih (p ++ [B]) _ _ endClean
    · simpa using none
    · by_cases c : Clean (dataWires e) (B.act s)
      · exact .inl c
      right
      intro all
      have a : Closed (dataWires e) B := all B (by simp)
      have b : ∀ A ∈ p, Closed (dataWires e) A :=
        fun A m => all A (by simp [m])
      exact c (clean_step a (start.resolve_right (not_not.mpr b)))

def transpose (t : List (Layer W)) := t.reverse.map Layer.dual

private theorem pull (t : List (Layer W)) {f : State W → Bool} (hf : LinearBit f) :
    LinearBit (f ∘ eval t) ∧ eval (transpose t) (f ∘ pulse) = (f ∘ eval t) ∘ pulse := by
  have app (a b : List (Layer W)) (s : State W) :
      eval (a ++ b) s = eval b (eval a s) := by
    induction a generalizing s with
    | nil => rfl
    | cons A a ih => exact ih _
  induction t with
  | nil => exact ⟨hf,rfl⟩
  | cons A t ih =>
    refine ⟨ih.1.pre A,?_⟩
    rw [show transpose (A :: t) = transpose t ++ [A.dual] by simp [transpose],
      app,ih.2,eval,eval,Layer.dual_coeff A ih.1]
    rfl

private theorem ext_bits {f g : State (Fin 5) → Bool} (hf : LinearBit f) (hg : LinearBit g)
    (eq : ∀ i, f (pulse i) = g (pulse i)) (s : State (Fin 5)) : f s = g s := by
  suffices ∀ A : Finset (Fin 5), ∀ x : State (Fin 5),
      (∀ i, i ∉ A → x i = false) → f x = g x from this .univ s (by simp)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro x hx
    have z : addBits x x = x := by funext i; simp [addBits,hx i (by simp)]
    rw [← z,hf _ _,hg _ _]
    simp
  | @insert i A hi ih =>
    intro x hx
    by_cases b : x i = true
    · have r : f (addBits x (pulse i)) = g (addBits x (pulse i)) := by
        apply ih
        intro j hj
        by_cases a : i = j
        · subst j; simp [addBits,b]
        simp [addBits,pulse_ne a,hx j (by simp [Ne.symm a,hj])]
      rw [hf _ _,hg _ _,eq] at r
      cases u : f x <;> cases v : g x <;> cases w : g (pulse i) <;> simp_all
    apply ih
    intro j hj
    by_cases a : i = j
    · subst j; exact Bool.eq_false_iff.mpr b
    exact hx j (by simp [Ne.symm a,hj])

theorem timed_delete (inj : Function.Injective e) {t : List (Layer W)} (h : Diagonal e t)
    (none : ¬Sandwich (dataWires e) t ∨ ¬Sandwich (dataWires e) (transpose t)) :
    ∀ x, eval (t.map (induced inj)) x = target x := by
  intro x
  let s : State W := fun w => if hw : dataWires e w then x hw.choose else false
  have ext : s ∘ e = x := by
    funext i
    have hi : dataWires e (e i) := ⟨i,rfl⟩
    simp only [Function.comp_apply,s,dif_pos hi,inj hi.choose_spec]
  rcases none with a|a
  · have clean : Clean (dataWires e) s := fun _ hw => dif_neg hw
    have eq := no_feedback inj [] t s (.inl clean) (h.2 s clean) a
    rw [h.1,ext] at eq
    exact eq.symm
  funext j
  let f := fun y : State W => y (e j)
  let g := fun y : State (Fin 5) => y j
  have u := pull t (f := f) (fun _ _ => rfl)
  have v := pull (t.map (induced inj)) (f := g) (fun _ _ => rfl)
  have pre : Clean (dataWires e) (f ∘ pulse) := by
    intro i hi
    exact pulse_ne (fun eq => hi ⟨j,eq.symm⟩)
  have post : Clean (dataWires e) (eval (transpose t) (f ∘ pulse)) := by
    rw [u.2]
    intro i hi
    have zero : pulse i ∘ e = fun _ => false :=
      funext fun k => pulse_ne (fun eq => hi ⟨k,eq.symm⟩)
    change (eval t (pulse i) ∘ e) j = false
    rw [h.1,zero]
    fin_cases j <;> rfl
  have eq := no_feedback inj [] (transpose t) _ (.inl pre) post a
  have comm : (transpose t).map (induced inj) = transpose (t.map (induced inj)) := by
    simp only [transpose,List.map_reverse,List.map_map]
    rfl
  have pa (i) : pulse (e i) ∘ e = pulse i := by
    funext k
    simp [pulse,inj.eq_iff]
  have fg : (f ∘ pulse) ∘ e = g ∘ pulse := funext fun i => congrFun (pa i) j
  rw [u.2,comm,fg,v.2] at eq
  have lin : LinearBit (g ∘ target) := by
    intro y z
    let lift := fun (b : State (Fin 5)) (w : W) =>
      if hw : dataWires e w then b hw.choose else false
    have extLift (b) : lift b ∘ e = b := by
      funext i
      have hi : dataWires e (e i) := ⟨i,rfl⟩
      simp only [Function.comp_apply,lift,dif_pos hi,inj hi.choose_spec]
    have rep (b) : f (eval t b) = g (target (b ∘ e)) := congrFun (h.1 b) j
    have b := u.1 (lift y) (lift z)
    simp only [Function.comp_apply,rep,show addBits (lift y) (lift z) ∘ e =
      addBits (lift y ∘ e) (lift z ∘ e) from rfl,extLift] at b
    exact b
  apply ext_bits v.1 lin _ x
  intro i
  exact (congrFun eq i).symm.trans (by
    change (eval t (pulse (e i)) ∘ e) j = target (pulse i) j
    rw [h.1,pa])

theorem timed_bound (inj : Function.Injective e) [Fintype W] {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R])
    (none : ¬Sandwich (dataWires e) [L,U,E,V,R] ∨
      ¬Sandwich (dataWires e) (transpose [L,U,E,V,R])) :
    18 + cross (dataWires e) [L,U,E,V,R] ≤ charge (dataWires e) [L,U,E,V,R] := by
  rw [endpoint_eq inj]
  have b := data_lower (induced inj L) (induced inj U) (induced inj E)
    (induced inj V) (induced inj R) (timed_delete inj h none)
  have c : 9 ≤ internal inj [L,U,E,V,R] := by simpa [internal,Nat.add_assoc] using b
  omega

end
end Q1Grover.Borrowed.Sharp.Penalty
