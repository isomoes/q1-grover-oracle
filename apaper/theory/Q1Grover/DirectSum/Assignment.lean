import Q1Grover.DirectSum.Charge

/-! Allocate an independent identity coordinate only when it carries a
return within the given component. Such a coordinate touches that
component in all four slots. The enlarged components remain disjoint. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer
variable {W : Type} {C D : W → Prop} {L U V R : Layer W}
  {a i j : W}

def Touch (C : W → Prop) (L : Layer W) (a : W) :=
  ∃ i, C i ∧ (L.gate i a ∨ L.gate a i)

theorem Touch.unique (dis : ∀ i, C i → D i → False)
    (p : Touch C L a) (q : Touch D L a) : False := by
  obtain ⟨i,hi,f|f⟩ := p <;> obtain ⟨j,hj,g|g⟩ := q
  · exact dis j ((L.in_eq f g) ▸ hi) hj
  · exact L.separate f g
  · exact L.separate g f
  exact dis j ((L.out_eq f g) ▸ hi) hj

theorem Touch.partner (p : Touch C L a) (g : L.gate i a ∨ L.gate a i) : C i := by
  obtain ⟨j,hj,f|f⟩ := p <;> rcases g with g|g
  · exact (L.in_eq f g) ▸ hj
  · exact (L.separate f g).elim
  · exact (L.separate g f).elim
  exact (L.out_eq f g) ▸ hj

theorem Fixed.rev (h : Fixed (run L U V R) a) : Fixed (run R V U L) a :=
  ⟨fun s => by simpa using (h.1 (run R V U L s)).symm,
    by simpa using (congrArg (run R V U L) h.2).symm⟩

private theorem fixed_shape (h : Fixed (run L U V R) a) (red : Reduced U V)
    (f : L.gate i a) (g : U.gate a j) : V.gate i a ∧ R.gate a j := by
  have prot : Protected (fun w => w ≠ a) (run L U V R) := by
    constructor
    · intro s w hw
      rw [Classical.byContradiction hw]
      exact h.1 s
    intro w hw
    rw [Classical.byContradiction hw]
    exact h.2
  have alt := prot.shape red (a := a) (fun n => n rfl) f g
  exact ⟨alt.1,alt.2.1⟩

/-- This is the *original* component `C` in both halves. -/
def Assigned (C : W → Prop) (L U V R : Layer W) (a : W) :=
  Fixed (run L U V R) a ∧
    ∃ i j, Path C L U i a j ∨ Path C R V i a j

def enlarge (C : W → Prop) (L U V R : Layer W) (a : W) :=
  C a ∨ Assigned C L U V R a

theorem Assigned.rev (h : Assigned C L U V R a) : Assigned C R V U L a := by
  obtain ⟨fixed,i,j,p⟩ := h
  exact ⟨fixed.rev,i,j,p.symm⟩

theorem enlarge_rev (C : W → Prop) (L U V R : Layer W) :
    enlarge C L U V R = enlarge C R V U L := by
  funext a
  exact propext ⟨Or.imp_right Assigned.rev,Or.imp_right Assigned.rev⟩

theorem Assigned.touches (h : Assigned C L U V R a) (red : Reduced U V) :
    Touch C L a ∧ Touch C U a ∧ Touch C V a ∧ Touch C R a := by
  obtain ⟨fixed,i,j,p|p⟩ := h
  · obtain ⟨ci,_,cj,f,g⟩ := p
    obtain ⟨v,r⟩ := fixed_shape fixed red f g
    exact ⟨⟨i,ci,.inl f⟩,⟨j,cj,.inr g⟩,⟨i,ci,.inl v⟩,⟨j,cj,.inr r⟩⟩
  obtain ⟨ci,_,cj,f,g⟩ := p
  obtain ⟨u,l⟩ := fixed_shape fixed.rev red.symm f g
  exact ⟨⟨j,cj,.inr l⟩,⟨i,ci,.inl u⟩,⟨j,cj,.inr g⟩,⟨i,ci,.inl f⟩⟩

theorem exclusive (red : Reduced U V) (dis : ∀ i, C i → D i → False)
    (p : Assigned C L U V R a) (q : Assigned D L U V R a) : False :=
  Touch.unique dis (p.touches red).1 (q.touches red).1

/-- A return across the new boundary cannot have an assigned endpoint.
If its middle wire were fixed, it would already have been assigned. -/
theorem closed (red : Reduced U V) (p : Path (enlarge C L U V R) L U i a j) :
    ¬Fixed (run L U V R) a := by
  obtain ⟨di,ha,dj,f,g⟩ := p
  have out : ¬C a := fun h => ha (.inl h)
  have ci := di.resolve_right (fun h => out ((h.touches red).1.partner (.inr f)))
  have cj := dj.resolve_right (fun h => out ((h.touches red).2.1.partner (.inl g)))
  exact fun fixed => ha (.inr ⟨fixed,i,j,.inl ⟨ci,out,cj,f,g⟩⟩)

structure Split (D : W → Prop) (H : State W → State W) : Prop where
  left : Independent D H
  right : Independent (other D) H

theorem Split.separated (h : Split D (run L U V R)) : Separated D (run L U V R) := by
  constructor
  · intro s clean a ha
    have same : Agree (other D) s (fun _ => false) := clean
    simpa [run] using h.right same a ha
  intro a i ha di
  have same : Agree D (pulse a) (fun _ => false) :=
    fun _ d => pulse_ne (fun e => ha (e ▸ d))
  simpa [run] using h.left same i di

private theorem backward (left : Independent D (run L U V R))
    (right : Independent (other D) (run L U V R)) :
    Independent D (run R V U L) := by
  classical
  intro x y same
  let z : State W := fun i => if D i then run R V U L x i else run R V U L y i
  have one : Agree D z (run R V U L x) := fun i hi => by simp [z,hi]
  have two : Agree (other D) z (run R V U L y) :=
    fun i hi => by simp [z,show ¬D i from hi]
  have a := left one
  have b := right two
  rw [undo] at a b
  have eq : run L U V R z = y := by
    funext i
    by_cases hi : D i
    · exact (a i hi).trans (same i hi)
    exact b i hi
  have back : z = run R V U L y := by rw [← eq,undo]
  exact back ▸ one.symm

theorem Split.rev (h : Split D (run L U V R)) : Split D (run R V U L) := by
  refine ⟨backward h.left h.right,backward h.right ?_⟩
  have eq : other (other D) = D := by funext i; simp [other]
  rw [eq]
  exact h.left

theorem sides (h : Split (enlarge C L U V R) (run L U V R)) (red : Reduced U V) :
    Side (enlarge C L U V R) L U V R ∧ Side (enlarge C L U V R) R V U L := by
  refine ⟨⟨h.separated,red,fun _ _ _ p => closed red p⟩,
    ⟨h.rev.separated,red.symm,?_⟩⟩
  rw [enlarge_rev C L U V R]
  exact fun _ _ _ p => closed red.symm p

end Q1Grover.Borrowed.DirectSum
