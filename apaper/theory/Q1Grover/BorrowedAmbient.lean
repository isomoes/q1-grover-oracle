import Q1Grover.BorrowedWorst

/-! Removing idle wires and extending a four-layer realization by idle wires. -/
namespace Q1Grover.Borrowed.Ambient

open Classical Layer
variable {I W : Type} {b : Nat}

def Four (F : State I → State I) (b : Nat) : Prop :=
  ∃ L U V R : Layer (I ⊕ Fin b), ∀ s,
    run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

/-- Feasibility under simultaneous width and gate budgets. -/
def FourCost [Fintype I] (F : State I → State I) (b g : Nat) : Prop :=
  ∃ L U V R : Layer (I ⊕ Fin b),
    (∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
    L.cost + U.cost + V.cost + R.cost ≤ g

def data {n b : Nat} (w : Fin n ⊕ Fin b) : Prop := ∃ i, Sum.inl i = w

private def push {p : I → W} (hp : Function.Injective p) (A : Layer I) : Layer W where
  gate x y := ∃ i j, A.gate i j ∧ p i = x ∧ p j = y
  out_eq := by
    rintro _ _ _ ⟨i,j,g,rfl,rfl⟩ ⟨k,l,h,e,rfl⟩
    exact congrArg p (A.out_eq g (hp e ▸ h : A.gate i l))
  in_eq := by
    rintro _ _ _ ⟨i,j,g,rfl,rfl⟩ ⟨k,l,h,rfl,e⟩
    exact congrArg p (A.in_eq g (hp e ▸ h : A.gate k j))
  separate := by
    rintro _ _ _ ⟨i,j,g,rfl,rfl⟩ ⟨k,l,h,e,rfl⟩
    exact A.separate g (hp e ▸ h : A.gate j l)

private def pull {p : I → W} (hp : Function.Injective p) (A : Layer W) : Layer I where
  gate i j := A.gate (p i) (p j)
  out_eq g h := hp (A.out_eq g h)
  in_eq g h := hp (A.in_eq g h)
  separate g h := A.separate g h

theorem map_cost [Fintype I] [Fintype W] {p : I → W} (hp : Function.Injective p)
    {A : Layer I} {B : Layer W} (sub : ∀ i j, A.gate i j → B.gate (p i) (p j)) :
    A.cost ≤ B.cost := by
  let f := fun z : I × I => (p z.1, p z.2)
  have one : Function.Injective f := fun _ _ h =>
    Prod.ext (hp (congrArg Prod.fst h)) (hp (congrArg Prod.snd h))
  have le : A.edges.image f ⊆ B.edges := by
    intro x hx
    obtain ⟨⟨i,j⟩,m,rfl⟩ := Finset.mem_image.mp hx
    exact mem_edges.mpr (sub i j (mem_edges.mp m))
  exact (Finset.card_image_of_injective _ one).symm.le.trans (Finset.card_le_card le)

private theorem push_cost [Fintype I] [Fintype W] {p : I → W} (hp : Function.Injective p)
    (A : Layer I) : (push hp A).cost ≤ A.cost := by
  let f := fun z : I × I => (p z.1, p z.2)
  have sub : (push hp A).edges ⊆ A.edges.image f := by
    intro x hx
    obtain ⟨i,j,g,u,v⟩ := mem_edges.mp hx
    exact Finset.mem_image.mpr ⟨(i,j),mem_edges.mpr g,Prod.ext u v⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

private theorem project {p : I → W} {A : Layer I} {B : Layer W}
    (gate : ∀ i j, A.gate i j ↔ B.gate (p i) (p j))
    (cover : ∀ i, B.Source i → ∃ j, p j = i) (s : State W) :
    B.act s ∘ p = A.act (s ∘ p) := by
  funext j
  rw [Function.comp_apply]
  by_cases h : B.Target (p j)
  · obtain ⟨w,g⟩ := h
    obtain ⟨i,rfl⟩ := cover w ⟨_,g⟩
    rw [hit g,hit ((gate i j).mpr g)]
    rfl
  rw [keep h, keep (show ¬ A.Target j from fun ⟨i,g⟩ => h ⟨_,(gate i j).mp g⟩)]
  rfl

private theorem sum_inj {J : Type} {e : I → W} {a : J → W}
    (he : Function.Injective e) (ha : Function.Injective a) (dis : ∀ i j, e i ≠ a j) :
    Function.Injective (Sum.elim e a) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (he h)
  · exact (dis i j h).elim
  · exact (dis j i h.symm).elim
  · exact congrArg Sum.inr (ha h)

variable {F : State I → State I} {e : I → W} {D : W → Prop}

private theorem place {L U V R : Layer (I ⊕ Fin b)}
    (h : ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr))
    (he : Function.Injective e)
    {a : Fin b → W} (ha : Function.Injective a) (dis : ∀ i j, e i ≠ a j) :
    ∃ P Q S T : Layer W, (∀ s, run P Q S T s ∘ e = F (s ∘ e)) ∧
      Restores (Set.range e) (run P Q S T) ∧
      (∀ w, w ∉ Set.range e → w ∉ Set.range a → P.Idle w ∧ Q.Idle w ∧ S.Idle w ∧ T.Idle w) ∧
      ∀ [Fintype I] [Fintype W],
        P.cost + Q.cost + S.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  let p := Sum.elim e a
  have hp : Function.Injective p := sum_inj he ha dis
  have act (A : Layer (I ⊕ Fin b)) (s : State W) :
      (push hp A).act s ∘ p = A.act (s ∘ p) := by
    apply project
    · intro i j
      refine ⟨fun g => ⟨i,j,g,rfl,rfl⟩,?_⟩
      rintro ⟨k,l,g,x,y⟩
      cases hp x
      cases hp y
      exact g
    · rintro _ ⟨_,i,j,_,rfl,_⟩
      exact ⟨i,rfl⟩
  have eq (s : State W) :
      run (push hp L) (push hp U) (push hp V) (push hp R) s ∘ p =
        Sum.elim (F (s ∘ e)) (s ∘ a) := by
    unfold run
    rw [act,act,act,act]
    exact h _
  have idle (w : W) (x : w ∉ Set.range e) (y : w ∉ Set.range a) (A : Layer (I ⊕ Fin b)) :
      (push hp A).Idle w := by
    have out : w ∉ Set.range p := by
      rintro ⟨i|j,rfl⟩
      · exact x ⟨i,rfl⟩
      · exact y ⟨j,rfl⟩
    exact ⟨fun ⟨_,i,_,_,g,_⟩ => out ⟨i,g⟩,fun ⟨_,_,j,_,_,g⟩ => out ⟨j,g⟩⟩
  refine ⟨_,_,_,_,fun s => funext fun i => congrFun (eq s) (.inl i),?_,
    fun w x y => ⟨idle w x y L,idle w x y U,idle w x y V,idle w x y R⟩,?_⟩
  case refine_2 =>
    intro _ _
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (push_cost hp L) (push_cost hp U))
      (push_cost hp V)) (push_cost hp R)
  intro s w x
  by_cases y : w ∈ Set.range a
  · obtain ⟨j,rfl⟩ := y
    exact congrFun (eq s) (.inr j)
  unfold run
  rw [keep (idle w x y R).2,keep (idle w x y V).2,keep (idle w x y U).2,keep (idle w x y L).2]

private theorem extend_layers {L U V R : Layer (I ⊕ Fin b)} {j : Nat}
    (h : ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) (le : b ≤ j) :
    ∃ P Q S T : Layer (I ⊕ Fin j),
      (∀ s, run P Q S T s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
      ∀ [Fintype I], P.cost + Q.cost + S.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨P,Q,S,T,eq,f,_,cost⟩ := place h (W := I ⊕ Fin j) (e := Sum.inl) Sum.inl_injective
    (a := fun i => .inr (Fin.castLE le i)) (fun _ _ g => Fin.ext (congrArg (@Fin.val j)
      (Sum.inr.inj g))) (fun _ _ h => nomatch h)
  refine ⟨P,Q,S,T,fun s => funext ?_,fun [_] => cost⟩
  rintro (i|k)
  · exact congrFun (eq s) i
  exact f s _ (fun ⟨_,h⟩ => nomatch h)

theorem Four.mono {j : Nat} (h : Four F b) (le : b ≤ j) : Four F j := by
  obtain ⟨_,_,_,_,eq⟩ := h
  obtain ⟨_,_,_,_,act,_⟩ := extend_layers eq le
  exact ⟨_,_,_,_,act⟩

theorem FourCost.four [Fintype I] {g : Nat} (h : FourCost F b g) : Four F b := by
  obtain ⟨_,_,_,_,eq,_⟩ := h
  exact ⟨_,_,_,_,eq⟩

theorem FourCost.mono [Fintype I] {j g : Nat} (h : FourCost F b g) (le : b ≤ j) :
    FourCost F j g := by
  obtain ⟨_,_,_,_,eq,c⟩ := h
  obtain ⟨_,_,_,_,act,cost⟩ := extend_layers eq le
  exact ⟨_,_,_,_,act,cost.trans c⟩

variable [Fintype W] {L U V R : Layer W}

private theorem pack (he : Function.Injective e) (range : ∀ w, D w ↔ ∃ i, e i = w)
    (f : Restores D (run L U V R)) (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e)) :
    ∃ P Q S T : Layer (I ⊕ Fin (usedBorrowed D L U V R).card),
      (∀ s, run P Q S T s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
      ∀ [Fintype I], P.cost + Q.cost + S.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  let S := usedBorrowed D L U V R
  let a : Fin S.card → W := fun j => (S.equivFin.symm j).val
  have out (j) : ¬D (a j) := (Finset.mem_filter.mp (S.equivFin.symm j).property).2.1
  let p := Sum.elim e a
  have hp : Function.Injective p := sum_inj he
    (fun _ _ g => S.equivFin.symm.injective (Subtype.ext g))
    (fun i j g => out j ((range _).mpr ⟨i,g⟩))
  have act (A : Layer W) (sub : ∀ w, L.Idle w ∧ U.Idle w ∧ V.Idle w ∧ R.Idle w → A.Idle w)
      (s : State W) : A.act s ∘ p = (pull hp A).act (s ∘ p) := by
    refine project (p := p) (A := pull hp A) (B := A) (fun _ _ => Iff.rfl) ?_ s
    intro w hw
    by_cases d : D w
    · obtain ⟨i,rfl⟩ := (range w).mp d
      exact ⟨.inl i,rfl⟩
    have mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,fun h => (sub w h).1 hw⟩
    exact ⟨.inr (S.equivFin ⟨w,mem⟩),congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩
  refine ⟨pull hp L,pull hp U,pull hp V,pull hp R,fun s => ?_,?_⟩
  case refine_2 =>
    intro _
    have le (A : Layer W) : (pull hp A).cost ≤ A.cost := map_cost hp fun _ _ h => h
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le L) (le U)) (le V)) (le R)
  let t := Function.extend p s (fun _ => false)
  have ht : t ∘ p = s := funext (hp.extend_apply s (fun _ => false))
  have proj : run L U V R t ∘ p = run (pull hp L) (pull hp U) (pull hp V) (pull hp R) s := by
    unfold run
    rw [act R (fun _ h => h.2.2.2),act V (fun _ h => h.2.2.1),
      act U (fun _ h => h.2.1),act L (fun _ h => h.1),ht]
  rw [← proj,← ht]
  funext w
  cases w with
  | inl i => exact congrFun (eq t) i
  | inr j => exact f t _ (out j)

theorem pack_cost [Fintype I] (he : Function.Injective e) (range : ∀ w, D w ↔ ∃ i, e i = w)
    (f : Restores D (run L U V R)) (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    {g : Nat} (cost : L.cost + U.cost + V.cost + R.cost ≤ g)
    (width : (usedBorrowed D L U V R).card ≤ b) : FourCost F b g := by
  obtain ⟨_,_,_,_,act,c⟩ := pack he range f eq
  exact FourCost.mono ⟨_,_,_,_,act,c.trans cost⟩ width

/-- The threshold applies to any specified enumeration of the data wires. -/
theorem four_iff_of_action (he : Function.Injective e) (range : ∀ w, D w ↔ ∃ i, e i = w)
    (f : Restores D (run L U V R)) (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e)) (b : Nat) :
    Four F b ↔ kStar D L U V R ≤ b := by
  constructor
  · intro h
    by_cases le : b ≤ borrowedCount D
    · let S := Finset.univ.filter fun w => ¬D w
      let a : Fin b → W := fun j => (S.equivFin.symm (Fin.castLE le j)).val
      have ha : Function.Injective a := fun _ _ g =>
        Fin.ext (congrArg (@Fin.val S.card) (S.equivFin.symm.injective (Subtype.ext g)))
      have out (j) : ¬D (a j) :=
        (Finset.mem_filter.mp (S.equivFin.symm (Fin.castLE le j)).property).2
      obtain ⟨_,_,_,_,realize⟩ := h
      obtain ⟨P,Q,X,T,act,rest,idle,_⟩ := place realize he ha
        (fun i j g => out j ((range _).mpr ⟨i,g⟩))
      have same : run P Q X T = run L U V R := by
        funext s w
        by_cases d : D w
        · obtain ⟨i,rfl⟩ := (range w).mp d
          exact congrFun ((act s).trans (eq s).symm) i
        exact (rest s w (mt (range w).mpr d)).trans (f s w d).symm
      have sub : usedBorrowed D P Q X T ⊆ Finset.univ.image a := by
        intro w hw
        obtain ⟨d,u⟩ := (Finset.mem_filter.mp hw).2
        have mem : w ∈ Set.range a := by_contra fun m => u (idle w (mt (range w).mpr d) m)
        obtain ⟨j,rfl⟩ := mem
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      exact (kStar_le D same).trans ((Finset.card_le_card sub).trans
        (Finset.card_image_le.trans (by simp)))
    exact (kStar_le D (L := L) (U := U) (V := V) (R := R) rfl).trans
      ((usedBorrowed_le D L U V R).trans (Nat.le_of_not_ge le))
  intro le
  obtain ⟨P,Q,X,T,same,width⟩ := kStar_attained D L U V R
  obtain ⟨_,_,_,_,act,_⟩ := pack (F := F) (L := P) (U := Q) (V := X) (R := T)
    he range (same.symm ▸ f) (by rw [same]; exact eq)
  exact Four.mono ⟨_,_,_,_,act⟩ (width.le.trans le)

theorem four_iff_with_action (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ (e : Fin (Width.dataCount D) → W)
      (F : State (Fin (Width.dataCount D)) → State (Fin (Width.dataCount D))),
      Function.Injective e ∧ (∀ w, D w ↔ ∃ i, e i = w) ∧
      (∀ s, run L U V R s ∘ e = F (s ∘ e)) ∧ (∀ b, Four F b ↔ kStar D L U V R ≤ b) := by
  let S := Finset.univ.filter D
  let e : Fin S.card → W := fun i => (S.equivFin.symm i).val
  have he : Function.Injective e := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  have range (w) : D w ↔ ∃ i, e i = w := by
    constructor
    · intro d
      have m : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩
      exact ⟨S.equivFin ⟨w,m⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩
    rintro ⟨i,rfl⟩
    exact (Finset.mem_filter.mp (S.equivFin.symm i).property).2
  let F := fun x => run L U V R (Function.extend e x (fun _ => false)) ∘ e
  have eq (s) : run L U V R s ∘ e = F (s ∘ e) := by
    funext i
    apply g _ _ ((range _).mpr ⟨i,rfl⟩)
    intro w d
    obtain ⟨j,rfl⟩ := (range w).mp d
    exact (he.extend_apply (s ∘ e) (fun _ => false) j).symm
  exact ⟨e,F,he,range,eq,four_iff_of_action he range f eq⟩

theorem four_iff (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ F : State (Fin (Width.dataCount D)) → State (Fin (Width.dataCount D)),
      ∀ b, Four F b ↔ kStar D L U V R ≤ b := by
  obtain ⟨_,F,_,_,_,h⟩ := four_iff_with_action f g
  exact ⟨F,h⟩

theorem count_data (n b : Nat) : Width.dataCount (@data n b) = n := by
  let e : Fin n → Fin n ⊕ Fin b := Sum.inl
  have he : Function.Injective e := Sum.inl_injective
  have set : Finset.univ.filter (@data n b) = Finset.univ.image e := by
    ext w; simp [data,e]
  rw [Width.dataCount,set,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]

theorem contract {n b : Nat} {F : State (Fin n) → State (Fin n)}
    {L U V R : Layer (Fin n ⊕ Fin b)}
    (h : ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) :
    Restores data (run L U V R) ∧ Independent data (run L U V R) ∧
    (∀ s, run L U V R s ∘ Sum.inl = F (s ∘ Sum.inl)) ∧
    ∀ j, Four F j ↔ kStar data L U V R ≤ j := by
  have f : Restores data (run L U V R) := by
    rintro s (i|j) out
    · exact (out ⟨i,rfl⟩).elim
    rw [h]; rfl
  have eq (s) : run L U V R s ∘ Sum.inl = F (s ∘ Sum.inl) := by rw [h]; rfl
  refine ⟨f,?_,eq,four_iff_of_action Sum.inl_injective (fun _ => Iff.rfl) f eq⟩
  rintro s t agree _ ⟨i,rfl⟩
  have same : s ∘ Sum.inl = t ∘ Sum.inl := funext fun j => agree _ ⟨j,rfl⟩
  exact congrFun ((eq s).trans ((congrArg F same).trans (eq t).symm)) i

theorem of_four {n b : Nat} {F : State (Fin n) → State (Fin n)} (h : Four F b) :
    ∃ L U V R : Layer (Fin n ⊕ Fin b), Width.dataCount (@data n b) = n ∧
      Restores data (run L U V R) ∧ Independent data (run L U V R) ∧
      ∀ j, Four F j ↔ kStar data L U V R ≤ j := by
  obtain ⟨L,U,V,R,act⟩ := h
  obtain ⟨f,g,_,iff⟩ := contract act
  exact ⟨L,U,V,R,count_data n b,f,g,iff⟩

end Q1Grover.Borrowed.Ambient
