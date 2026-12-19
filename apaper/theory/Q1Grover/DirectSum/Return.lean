import Q1Grover.BorrowedReduction

/-! A two-step return across a block boundary. The action on the
complement may be arbitrary. We use preservation of the two coordinate
subspaces, and delete common gates of the middle layers in advance. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer
variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j a b c k : W} {s : State W}

def Fixed (F : State W → State W) (a : W) :=
  (∀ x, F x a = x a) ∧ F (pulse a) = pulse a

structure Separated (D : W → Prop) (F : State W → State W) : Prop where
  inside : ∀ ⦃s⦄, Clean D s → Clean D (F s)
  outside : ∀ ⦃a j⦄, ¬D a → D j → F (pulse a) j = false

def Path (D : W → Prop) (L U : Layer W) (i a j : W) :=
  D i ∧ ¬D a ∧ D j ∧ L.gate i a ∧ U.gate a j

theorem clean_pulse (h : D i) : Clean D (pulse i) :=
  fun _ hn => pulse_ne (fun e => hn (e ▸ h))

theorem pulse_two (g : L.gate i a) (x : L.act (pulse i) k = true) :
    k = i ∨ k = a := by
  by_cases e : i = k
  · exact .inl e.symm
  exact .inr (L.out_eq ((pulse_other e).mp x) g)

theorem changed (h : L.act s i ≠ s i) : ∃ k, L.gate k i ∧ s k = true := by
  by_cases t : L.Target i
  · obtain ⟨k,t⟩ := t
    exact ⟨k,t,by cases e : s k <;> simp_all [hit t]⟩
  exact (h (keep t _)).elim

theorem rise (h : L.act s i = true) (z : s i = false) :
    ∃ k, L.gate k i ∧ s k = true :=
  changed (by rw [h,z]; decide)

theorem fall (h : L.act s i = false) (z : s i = true) :
    ∃ k, L.gate k i ∧ s k = true :=
  changed (by rw [h,z]; decide)

theorem Path.arrives (p : Path D L U i a j) (hr : Reduced U V) :
    V.act (U.act (pulse a)) j = true := by
  have g := p.2.2.2.2
  have z := (pulse_other (ne g)).mpr g
  cases e : V.act (U.act (pulse a)) j
  · obtain ⟨k,t,y⟩ := fall e z
    rcases pulse_two g y with rfl|rfl
    · exact (hr g t).elim
    exact (ne t rfl).elim
  rfl

theorem rescue (h : Separated D (run L U V R)) (f : L.gate i a)
    (ha : ¬D a) (hk : D k) (one : V.act (U.act (pulse a)) k = true) :
    ∃ b, ¬D b ∧ R.gate b k ∧ V.act (U.act (pulse a)) b = true := by
  have endAt (j) (dj : D j) := h.outside ha dj
  simp only [run,pulse_fixed (not_source f)] at endAt
  obtain ⟨b,r,live⟩ := fall (endAt _ hk) one
  refine ⟨b,fun db => ?_,r,live⟩
  have z := endAt _ db
  rw [ctrl r,live] at z
  contradiction

/-- A path going back into the very same position would leave its
pulse only at `a`. The remaining two layers cannot clear that exterior
pulse without leaving a copy of the input `a` inside. -/
theorem Path.distinct (p : Path D L U i a j) (h : Separated D (run L U V R))
    (hr : Reduced U V) : i ≠ j := by
  rintro rfl
  obtain ⟨di,ha,_,f,g⟩ := p
  have mid : U.act (L.act (pulse i)) = pulse a := by
    have eq : L.act (pulse i) = U.act (pulse a) := by
      funext k
      by_cases ik : i = k
      · subst k
        rw [pulse_own,(pulse_other (ne g)).mpr g]
      by_cases ak : a = k
      · subst k
        rw [pulse_own,(pulse_other (ne f)).mpr f]
      rw [Bool.eq_iff_iff,pulse_other ik,pulse_other ak]
      exact iff_of_false (fun t => ak (L.out_eq f t)) (fun t => ik (U.out_eq g t))
    rw [eq,inv]
  have clear := h.inside (clean_pulse di) a ha
  rw [run,mid] at clear
  obtain ⟨k,r,x⟩ := fall clear (V.pulse_own a)
  have v := (pulse_other (ne r).symm).mp x
  have dk : D k := by
    apply Classical.byContradiction
    intro nk
    have z := h.inside (clean_pulse di) k nk
    rw [run,mid,ctrl r,x] at z
    contradiction
  have no : U.act (pulse a) k = false := Bool.eq_false_iff.mpr fun live => by
    rcases pulse_two g live with e|e <;> subst k
    · exact ne v rfl
    exact hr g v
  have z := h.outside ha dk
  rw [run,pulse_fixed (not_source f),ctrl r,hit v,no,pulse_own] at z
  contradiction

theorem from_pair (f : L.gate i a) (g : U.gate a j) (ha : a ≠ b)
    (hi : i ≠ b) (x : U.act (L.act (pulse i)) b = true) :
    U.gate i b ∨ b = j := by
  have z : L.act (pulse i) b = false :=
    Bool.eq_false_iff.mpr fun t => (pulse_two f t).elim (fun e => hi e.symm) (fun e => ha e.symm)
  obtain ⟨k,u,y⟩ := rise x z
  rcases pulse_two f y with rfl|rfl
  · exact .inl u
  exact .inr (U.out_eq u g)

private theorem other (p : Path D L U i a j) (h : Separated D (run L U V R))
    (hr : Reduced U V) (hb : ¬D b) (r : R.gate b j) (ab : a ≠ b)
    (x : V.act (U.act (pulse a)) b = true) : U.gate i b := by
  have ij := p.distinct h hr
  obtain ⟨di,ha,dj,f,g⟩ := p
  have bj : b ≠ j := ne r
  have z : U.act (pulse a) b = false :=
    Bool.eq_false_iff.mpr fun t => (pulse_two g t).elim (fun e => ab e.symm) bj
  obtain ⟨k,v,live⟩ := rise x z
  have input : U.act (L.act (pulse i)) k = true := by
    have one := (pulse_other (ne f)).mpr f
    rcases pulse_two g live with e|e <;> subst k
    · rw [ctrl g,one]
    have off : L.act (pulse i) j = false :=
      Bool.eq_false_iff.mpr fun t => (pulse_two f t).elim (Ne.symm ij) (Ne.symm (ne g))
    rw [hit g,off,one]
    rfl
  have endAt := h.inside (clean_pulse di) b hb
  rw [run,ctrl r,hit v,input] at endAt
  have on : U.act (L.act (pulse i)) b = true := by simpa using endAt
  exact (from_pair f g ab (fun e => hb (e ▸ di)) on).resolve_right bj

private theorem same (p : Path D L U i a j) (h : Separated D (run L U V R))
    (r : R.gate a j) :
    (∃ b, ¬D b ∧ U.gate i b) ∨
    (V.gate i a ∧ ∀ ⦃s⦄, Clean D s → U.act (L.act s) i = s i) := by
  obtain ⟨di,ha,dj,f,g⟩ := p
  have clear (s) (hs : Clean D s) := h.inside hs a ha
  simp only [run,ctrl r] at clear
  have one : U.act (L.act (pulse i)) a = true := by
    rw [ctrl g,(pulse_other (ne f)).mpr f]
  obtain ⟨c,v,x⟩ := fall (clear _ (clean_pulse di)) one
  have carries (s) (hs : Clean D s) : U.act (L.act s) c = s i := by
    have e := clear s hs
    rw [hit v,ctrl g,hit f,hs _ ha] at e
    exact (by decide : ∀ x y : Bool, ((false ^^ x) ^^ y) = false → y = x) _ _ e
  by_cases ic : i = c
  · subst c; exact .inr ⟨v,fun _ t => carries _ t⟩
  have outer : ¬D c := by
    intro dc
    have eq := carries _ (clean_pulse dc)
    rw [pulse_ne (Ne.symm ic)] at eq
    obtain ⟨w,t,u⟩ := fall eq (L.pulse_own c)
    have cw : c ≠ w := (ne t).symm
    have l := (pulse_other cw).mp u
    rcases from_pair f g (ne v).symm ic x with edge|rfl
    · exact L.separate l ((U.in_eq edge t) ▸ f : L.gate w a)
    exact ic (L.in_eq f ((U.in_eq t g) ▸ l : L.gate c a))
  exact .inl ⟨c,outer,(from_pair f g (ne v).symm ic x).resolve_right
    (fun e => outer (e.symm ▸ dj))⟩

/-- A second launch into the exterior, or a repeated two-gate relay.
In the latter case `i` is unchanged on the inner coordinate subspace. -/
theorem Path.routes (p : Path D L U i a j) (h : Separated D (run L U V R))
    (hr : Reduced U V) :
    ((∃ b, ¬D b ∧ R.gate b j) ∧ (∃ c, ¬D c ∧ U.gate i c)) ∨
    (R.gate a j ∧ V.gate i a ∧ ∀ ⦃s⦄, Clean D s → U.act (L.act s) i = s i) := by
  obtain ⟨b,hb,r,x⟩ := rescue h p.2.2.2.1 p.2.1 p.2.2.1 (p.arrives hr)
  by_cases ab : a = b
  · subst b
    rcases same p h r with ⟨c,hc,u⟩|⟨v,w⟩
    · exact .inl ⟨⟨a,p.2.1,r⟩,c,hc,u⟩
    exact .inr ⟨r,v,w⟩
  exact .inl ⟨⟨b,hb,r⟩,b,hb,other p h hr hb r ab x⟩

end Q1Grover.Borrowed.DirectSum
