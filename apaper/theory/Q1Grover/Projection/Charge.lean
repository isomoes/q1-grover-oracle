import Q1Grover.Minimum.Deadline

/-! A lower bound for a sequence of matching layers. Columns are arbitrary
test inputs. Keep some of them as a second, coarser observation. A changed
row is charged once, and each new projected output value confined to rows
with zero initial projection is charged once more. -/
namespace Q1Grover.Borrowed.Projection
open Classical Finset Minimum
noncomputable section

variable {I W A T : Type}

abbrev blank (I : Type) : State I := fun _ => false

def project (p : State I) (x : State I) : State I := fun i => p i && x i

theorem project_blank (p : State I) : project p (blank I) = blank I := by
  funext i
  simp [project,blank]

/-- A list of changed rows and a list of distinct projected values.
Each marked value may occur at more than one output position. -/
structure Certificate (u v : W → State I) (p : State I) (a : A → W) (z : T → State I) :
    Prop where
  positions : Function.Injective a
  changed : ∀ i, u (a i) ≠ v (a i)
  distinct : Function.Injective z
  nonzero : ∀ i, z i ≠ blank I
  missing : ∀ i w, project p (u w) ≠ z i
  occurs : ∀ i, ∃ w, project p (v w) = z i
  origin : ∀ i w, project p (v w) = z i → project p (u w) = blank I

variable {u v x : W → State I} {p : State I} {a : A → W} {z : T → State I}
  {L : Layer W} {c w : W}

def advance (M : Layer W) (x : W → State I) (j : W) (i : I) :=
  M.act (fun k => x k i) j

theorem unchanged (h : ¬L.Target w) : advance L x w = x w :=
  funext fun _ => Layer.keep h _

theorem copy (g : L.gate c w) (zero : project p (x w) = blank I) :
    project p (advance L x w) = project p (x c) := by
  funext i
  have h := congrFun zero i
  cases e : p i
  · simp [project,e]
  have b : x w i = false := by simpa [project,e,blank] using h
  simp [project,e,advance,Layer.hit g,b]

private def due (u v : W → State I) (p : State I) (a : A → W) (z : T → State I)
    (x : W → State I) : A ⊕ T → Prop
  | .inl i => if project p (u (a i)) = blank I then x (a i) = u (a i)
    else x (a i) ≠ v (a i)
  | .inr i => ∀ j, project p (x j) ≠ z i

private def paid (a : A → W) (p : State I) (z : T → State I)
    (y : W → State I) (w : W) : A ⊕ T → Prop
  | .inl i => w = a i
  | .inr i => project p (y w) = z i

private theorem row_tag {i : A} {t : T} (h : Certificate u v p a z) (g : L.gate c (a i))
    (before : due u v p a z x (.inl i))
    (after : ¬due u v p a z (advance L x) (.inl i))
    (absent : due u v p a z x (.inr t))
    (hit : project p (advance L x (a i)) = z t) : False := by
  by_cases e : project p (u (a i)) = blank I
  · have eq : x (a i) = u (a i) := by simpa only [due,if_pos e] using before
    exact absent c ((copy g (by rw [eq,e] : project p (x (a i)) = blank I)).symm.trans hit)
  have eq : advance L x (a i) = v (a i) := by
    simpa only [due,if_neg e,not_not] using after
  rw [eq] at hit
  exact e (h.origin t _ hit)

private theorem unique {i j : A ⊕ T} (h : Certificate u v p a z) (g : L.gate c w)
    (bi : due u v p a z x i) (ai : ¬due u v p a z (advance L x) i)
    (bj : due u v p a z x j) (aj : ¬due u v p a z (advance L x) j)
    (pi : paid a p z (advance L x) w i) (pj : paid a p z (advance L x) w j) : i = j := by
  rcases i with i|i <;> rcases j with j|j <;> simp only [paid] at pi pj
  · exact congrArg Sum.inl (h.positions (pi.symm.trans pj))
  · subst w; exact (row_tag h g bi ai bj pj).elim
  · subst w; exact (row_tag h g bj aj bi pi).elim
  exact congrArg Sum.inr (h.distinct (pi.symm.trans pj))

/-- At equality every update has one of these three explanations. -/
def Charged (u v : W → State I) (p : State I) (x y : W → State I) (w : W) :=
  (project p (u w) = blank I ∧ x w = u w ∧ y w ≠ u w) ∨
  (project p (u w) ≠ blank I ∧ x w ≠ v w ∧ y w = v w) ∨
  ((∃ i, project p (v i) = project p (y w)) ∧ project p (y w) ≠ blank I ∧
    ∀ j, project p (x j) ≠ project p (y w))

def Tight (u v : W → State I) (p : State I) : List (Layer W) → (W → State I) → Prop
  | [], x => x = v
  | L :: ls, x => (∀ ⦃c w⦄, L.gate c w → Charged u v p x (advance L x) w) ∧
      Tight u v p ls (advance L x)

private theorem classify {j : A ⊕ T} (h : Certificate u v p a z)
    (b : due u v p a z x j) (d : ¬due u v p a z (advance L x) j)
    (e : paid a p z (advance L x) w j) : Charged u v p x (advance L x) w := by
  cases j with
  | inl i =>
    change w = a i at e
    subst w
    by_cases zero : project p (u (a i)) = blank I
    · simp only [due,if_pos zero] at b d
      exact .inl ⟨zero,b,d⟩
    simp only [due,if_neg zero,not_not] at b d
    exact .inr (.inl ⟨zero,b,d⟩)
  | inr t =>
    change project p (advance L x w) = z t at e
    right; right
    rw [e]
    exact ⟨h.occurs t,h.nonzero t,b⟩

variable [Fintype W] [Fintype A] [Fintype T]

private def jobs (u v : W → State I) (p : State I) (a : A → W) (z : T → State I)
    (x : W → State I) := univ.filter (due u v p a z x)

private theorem one (h : Certificate u v p a z) (L : Layer W) (x : W → State I) :
    (jobs u v p a z x).card ≤ L.cost + (jobs u v p a z (advance L x)).card ∧
    (L.cost + (jobs u v p a z (advance L x)).card ≤ (jobs u v p a z x).card →
      ∀ ⦃c w⦄, L.gate c w → Charged u v p x (advance L x) w) := by
  let X := jobs u v p a z x
  let Y := jobs u v p a z (advance L x)
  have out {j : A ⊕ T} (hj : j ∈ X \ Y) :
      due u v p a z x j ∧ ¬due u v p a z (advance L x) j := by
    simpa only [X,Y,jobs,mem_sdiff,mem_filter,mem_univ,true_and] using hj
  have find (j : ↥(X \ Y)) : ∃ e : ↥L.edges, paid a p z (advance L x) e.val.2 j.val := by
    obtain ⟨j,hj⟩ := j
    obtain ⟨b,d⟩ := out hj
    cases j with
    | inl i =>
      have hot : L.Target (a i) := by
        by_contra no
        apply d
        simpa only [due,unchanged no] using b
      obtain ⟨k,g⟩ := hot
      exact ⟨⟨(k,a i),Layer.mem_edges.mpr g⟩,rfl⟩
    | inr t =>
      have ex : ∃ w, project p (advance L x w) = z t := by
        by_contra no
        exact d fun w e => no ⟨w,e⟩
      obtain ⟨w,eq⟩ := ex
      have hot : L.Target w := by
        by_contra no
        rw [unchanged no] at eq
        exact b w eq
      obtain ⟨k,g⟩ := hot
      exact ⟨⟨(k,w),Layer.mem_edges.mpr g⟩,eq⟩
  let f := fun j => (find j).choose
  have inj : Function.Injective f := by
    intro i j e
    have pi : paid a p z (advance L x) (f j).val.2 i.val := e ▸ (find i).choose_spec
    exact Subtype.ext (unique h (Layer.mem_edges.mp (f j).property)
      (out i.property).1 (out i.property).2 (out j.property).1 (out j.property).2
      pi (find j).choose_spec)
  have price : (X \ Y).card ≤ L.cost := card_le_card_of_injective inj
  have cover : X ⊆ (X \ Y) ∪ Y := by
    intro i hi
    by_cases hy : i ∈ Y
    · exact mem_union_right _ hy
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hy⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  refine ⟨size.trans (Nat.add_le_add price le_rfl),?_⟩
  intro cap c w g
  have eq : Fintype.card ↥(X \ Y) = Fintype.card ↥L.edges := by
    rw [Fintype.card_coe,Fintype.card_coe,← Layer.cost]
    exact Nat.le_antisymm price (Nat.le_of_add_le_add_right (cap.trans size))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2
  obtain ⟨i,e⟩ := onto ⟨(c,w),Layer.mem_edges.mpr g⟩
  have t : paid a p z (advance L x) (f i).val.2 i.val := (find i).choose_spec
  rw [e] at t
  exact classify h (out i.property).1 (out i.property).2 t

def price (ls : List (Layer W)) := (ls.map Layer.cost).sum

def runRows (ls : List (Layer W)) (x : W → State I) (j : W) (i : I) :=
  applyLayers ls (fun w => x w i) j

private theorem chain (h : Certificate u v p a z) (ls : List (Layer W)) (x : W → State I)
    (acts : runRows ls x = v) :
    (jobs u v p a z x).card ≤ price ls ∧
    (price ls ≤ (jobs u v p a z x).card → Tight u v p ls x) := by
  induction ls generalizing x with
  | nil =>
    change x = v at acts
    subst x
    have finish : jobs u v p a z v = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro (i|i) hi
      · have t := (mem_filter.mp hi).2
        simp [due,Ne.symm (h.changed i)] at t
      obtain ⟨w,e⟩ := h.occurs i
      exact (mem_filter.mp hi).2 w e
    exact ⟨by rw [finish,card_empty]; exact Nat.zero_le _,fun _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨first,head⟩ := one h l x
    obtain ⟨rest,tail⟩ := ih (advance l x) acts
    rw [show price (l :: ls) = l.cost + price ls from by simp [price]]
    exact ⟨by omega,fun cap => ⟨head (by omega),tail (by omega)⟩⟩

omit [Fintype W] in
private theorem initial (h : Certificate u v p a z) :
    (jobs u v p a z u).card = Fintype.card A + Fintype.card T := by
  have start : jobs u v p a z u = univ := by
    apply eq_univ_of_forall
    rintro (i|i)
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp [due,h.changed i]
    exact mem_filter.mpr ⟨mem_univ _,h.missing i⟩
  rw [start,card_univ,Fintype.card_sum]

theorem Certificate.lower (h : Certificate u v p a z) {ls : List (Layer W)}
    (acts : runRows ls u = v) : Fintype.card A + Fintype.card T ≤ price ls := by
  rw [← initial h]
  exact (chain h ls u acts).1

theorem Certificate.tight (h : Certificate u v p a z) {ls : List (Layer W)}
    (acts : runRows ls u = v) (cost : price ls ≤ Fintype.card A + Fintype.card T) :
    Tight u v p ls u := by
  rw [← initial h] at cost
  exact (chain h ls u acts).2 cost

end
end Q1Grover.Borrowed.Projection
