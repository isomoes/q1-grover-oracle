import Q1Grover.BorrowedPenalty

/-! One-way cuts in parallel XOR circuits. A direction used in only one
layer is impossible when the corresponding coordinate space is invariant. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open Classical
open BorrowedExample (dataWires induced induced_act)
noncomputable section
variable {W : Type} {D : W → Prop} {e : Fin 5 → W}

def eval : List (Layer W) → State W → State W
  | [], s => s
  | A :: t, s => eval t (A.act s)

def Closed (D : W → Prop) (A : Layer W) : Prop :=
  ∀ ⦃i j⦄, A.gate i j → D i → D j

def rounds (D : W → Prop) (t : List (Layer W)) :=
  (t.filter fun A => decide (¬Closed D A)).length

theorem clean_step {A : Layer W} (h : Closed D A) {s : State W}
    (hs : Clean D s) : Clean D (A.act s) := by
  intro j hj
  by_cases t : A.Target j
  · obtain ⟨i,g⟩ := t
    rw [Layer.hit g,hs j hj,hs i (fun hi => hj (h g hi))]
    rfl
  rw [Layer.keep t,hs j hj]

private theorem clean_back {t : List (Layer W)} (zero : rounds D t = 0)
    {s : State W} (h : Clean D (eval t s)) : Clean D s := by
  induction t generalizing s with
  | nil => exact h
  | cons A t ih =>
    by_cases a : Closed D A
    · have u := clean_step a (ih (by simpa [rounds,a] using zero) h)
      rwa [Layer.inv] at u
    simp [rounds,a] at zero

theorem one_round {t : List (Layer W)}
    (stable : ∀ s, Clean D s → Clean D (eval t s)) (few : rounds D t ≤ 1) :
    ∀ A ∈ t, Closed D A := by
  induction t with
  | nil => simp
  | cons A t ih =>
    by_cases a : Closed D A
    · have tail : ∀ s, Clean D s → Clean D (eval t s) := by
        intro s hs
        have h := stable _ (clean_step a hs)
        rwa [eval,Layer.inv] at h
      exact List.forall_mem_cons.mpr ⟨a,ih tail (by simpa [rounds,a] using few)⟩
    have zero : rounds D t = 0 := by simpa [rounds,a] using few
    exfalso
    apply a
    intro i j g hi
    by_contra hj
    have init : Clean D (pulse i) := fun _ hx => pulse_ne (by rintro rfl; contradiction)
    have bad := clean_back zero (s := A.act (pulse i)) (stable _ init) j hj
    rw [Layer.hit g,pulse_self,pulse_ne (Layer.ne g)] at bad
    contradiction

def Diagonal (e : Fin 5 → W) (t : List (Layer W)) : Prop :=
  (∀ s, eval t s ∘ e = target (s ∘ e)) ∧
  (∀ s, Clean (dataWires e) s → Clean (dataWires e) (eval t s))

def Sparse (e : Fin 5 → W) (t : List (Layer W)) : Prop :=
  rounds (dataWires e) t ≤ 1 ∨ rounds (fun x => ¬dataWires e x) t ≤ 1

private theorem opposite {t : List (Layer W)} (h : Diagonal e t) :
    ∀ s, Clean (fun x => ¬dataWires e x) s →
      Clean (fun x => ¬dataWires e x) (eval t s) := by
  intro s hs x hx
  obtain ⟨i,rfl⟩ := not_not.mp hx
  have zero : s ∘ e = fun _ => false := funext fun j => hs _ (not_not.mpr ⟨j,rfl⟩)
  have eq := h.1 s
  rw [zero] at eq
  exact (congrFun eq i).trans (by fin_cases i <;> rfl)

theorem project (inj : Function.Injective e) (t : List (Layer W))
    (s : State W)
    (ok : (Clean (dataWires e) s ∧ ∀ A ∈ t, Closed (dataWires e) A) ∨
      ∀ A ∈ t, Closed (fun x => ¬dataWires e x) A) :
    eval t s ∘ e = eval (t.map (induced inj)) (s ∘ e) := by
  induction t generalizing s with
  | nil => rfl
  | cons A t ih =>
    rw [List.map_cons,eval,eval,ih]
    · congr 1
      rw [← induced_act inj]
      funext i
      rcases ok with ⟨hs,_⟩|h
      · exact A.restrict_agree hs _ ⟨i,rfl⟩
      have inside : dataWires e (e i) := ⟨i,rfl⟩
      simp only [Function.comp_apply]
      by_cases hit : A.Target (e i)
      · obtain ⟨j,g⟩ := hit
        have hj : dataWires e j := by
          by_contra bad
          exact h A (by simp) g bad inside
        rw [Layer.hit g,Layer.hit (L := A.restrict (dataWires e)) (i := j) ⟨g,hj,inside⟩]
      rw [Layer.keep hit, Layer.keep (L := A.restrict (dataWires e))
        (fun ⟨_,g⟩ => hit ⟨_,g.1⟩)]
    · rcases ok with ⟨hs,h⟩|h
      · exact .inl ⟨clean_step (h A (by simp)) hs,(List.forall_mem_cons.mp h).2⟩
      exact .inr (List.forall_mem_cons.mp h).2

theorem sparse_delete (inj : Function.Injective e) {t : List (Layer W)}
    (h : Diagonal e t) (few : Sparse e t) :
    ∀ x, eval (t.map (induced inj)) x = target x := by
  intro x
  let s : State W := fun w => if hw : dataWires e w then x hw.choose else false
  have ext : s ∘ e = x := by
    funext i
    have hi : dataWires e (e i) := ⟨i,rfl⟩
    simp only [Function.comp_apply,s,dif_pos hi,inj hi.choose_spec]
  have eq := h.1 s
  rw [project inj,ext] at eq
  · exact eq
  rcases few with a|a
  · exact .inl ⟨fun _ hw => dif_neg hw,one_round h.2 a⟩
  exact .inr (one_round (opposite h) a)

variable [Fintype W]

def sent (D : W → Prop) (A : Layer W) :=
  (A.edges.filter fun p => D p.1 ∧ ¬D p.2).card

def cross (D : W → Prop) (t : List (Layer W)) :=
  (t.map fun A => sent D A + sent (fun w => ¬D w) A).sum

private theorem rounds_le (D : W → Prop) (A : Layer W) :
    (if Closed D A then 0 else 1) ≤ sent D A := by
  split
  · exact Nat.zero_le _
  next h =>
    unfold Closed at h
    push Not at h
    obtain ⟨i,j,g,hi,hj⟩ := h
    exact Finset.card_pos.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Layer.mem_edges.mpr g,hi,hj⟩⟩

theorem sparse_of_three {t : List (Layer W)} (few : cross (dataWires e) t ≤ 3) :
    Sparse e t := by
  let D := dataWires e
  let F := fun w => ¬D w
  have le (u : List (Layer W)) : rounds D u + rounds F u ≤ cross D u := by
    induction u with
    | nil => simp [rounds,cross]
    | cons A u ih =>
      have a := rounds_le D A
      have b := rounds_le F A
      change _ ≤ cross D (A :: u)
      rw [show cross D (A :: u) = sent D A + sent F A + cross D u by simp [cross,F]]
      by_cases d : Closed D A <;> by_cases f : Closed F A <;>
        simp [rounds,d,f] at a b ih ⊢ <;> omega
  have bound := (le t).trans few
  change rounds D t ≤ 1 ∨ rounds F t ≤ 1
  omega

omit [Fintype W] in
theorem sparse_internal (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) (few : Sparse e [L,U,E,V,R]) :
    9 ≤ (induced inj L).cost + (induced inj U).cost + (induced inj E).cost +
      (induced inj V).cost + (induced inj R).cost :=
  data_lower _ _ _ _ _ (sparse_delete inj h few)

def endpoints (D : W → Prop) (A : Layer W) :=
  (A.edges.filter fun p => D p.1).card + (A.edges.filter fun p => D p.2).card

def charge (D : W → Prop) (t : List (Layer W)) :=
  (t.map (endpoints D)).sum

def internal (inj : Function.Injective e) (t : List (Layer W)) :=
  (t.map fun A => (induced inj A).cost).sum

theorem endpoint_eq (inj : Function.Injective e) (t : List (Layer W)) :
    charge (dataWires e) t = 2 * internal inj t + cross (dataWires e) t := by
  let D := dataWires e
  induction t with
  | nil => simp [charge,internal,cross]
  | cons A t ih =>
    let f := fun p : Fin 5 × Fin 5 => (e p.1,e p.2)
    have eq : (A.edges.filter fun p => D p.1 ∧ D p.2) = (induced inj A).edges.image f := by
      ext ⟨x,y⟩
      simp only [Finset.mem_filter,Layer.mem_edges,Finset.mem_image]
      constructor
      · rintro ⟨g,⟨i,rfl⟩,⟨j,rfl⟩⟩
        exact ⟨(i,j),g,rfl⟩
      rintro ⟨⟨i,j⟩,g,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨g,⟨i,rfl⟩,⟨j,rfl⟩⟩
    have c := congrArg Finset.card eq
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h =>
      Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h)))] at c
    have a := Finset.card_filter_add_card_filter_not
      (s := A.edges.filter fun p => D p.1) (fun p => D p.2)
    have b := Finset.card_filter_add_card_filter_not
      (s := A.edges.filter fun p => D p.2) (fun p => D p.1)
    have x : endpoints D A = 2 * (induced inj A).cost + (sent D A + sent (fun w => ¬D w) A) := by
      unfold endpoints sent Layer.cost
      simp only [Finset.filter_filter,not_not] at a b ⊢
      simp only [show ∀ p : W × W, (D p.2 ∧ D p.1) ↔ (D p.1 ∧ D p.2) from fun _ => and_comm,
        show ∀ p : W × W, (D p.2 ∧ ¬D p.1) ↔ (¬D p.1 ∧ D p.2) from fun _ => and_comm] at b
      omega
    change endpoints D A + charge D t = 2 * ((induced inj A).cost + internal inj t) +
      (sent D A + sent (fun w => ¬D w) A + cross D t)
    change charge D t = 2 * internal inj t + cross D t at ih
    omega

theorem sparse_bound (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) (few : Sparse e [L,U,E,V,R]) :
    18 + cross (dataWires e) [L,U,E,V,R] ≤ charge (dataWires e) [L,U,E,V,R] := by
  rw [endpoint_eq inj]
  have b : 9 ≤ internal inj [L,U,E,V,R] := by
    simpa [internal,Nat.add_assoc] using sparse_internal inj h few
  omega

/-- The remaining finite-budget obligation for the local argument. -/
theorem residual (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) (bad : charge (dataWires e) [L,U,E,V,R] < 18) :
    ¬Sparse e [L,U,E,V,R] ∧ 4 ≤ cross (dataWires e) [L,U,E,V,R] ∧
      internal inj [L,U,E,V,R] ≤ 6 := by
  have ns : ¬Sparse e [L,U,E,V,R] := fun a => by
    have := sparse_bound inj h a
    omega
  have c : 4 ≤ cross (dataWires e) [L,U,E,V,R] := by
    by_contra low
    exact ns (sparse_of_three (by omega))
  rw [endpoint_eq inj] at bad
  exact ⟨ns,c,by omega⟩

end
end Q1Grover.Borrowed.Sharp.Penalty
