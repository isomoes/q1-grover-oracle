import Q1Grover.DirectSum.Return

/-! Scheduling constraints for a return. A busy launch position forces
both the repeated relay and an additional edge leaving the block, unless
the relay wire is an independent identity coordinate. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer
variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j a b c k : W} {s : State W}

structure Side (D : W → Prop) (L U V R : Layer W) : Prop where
  sep : Separated D (run L U V R)
  red : Reduced U V
  assigned : ∀ ⦃i a j⦄, Path D L U i a j → ¬Fixed (run L U V R) a

theorem Side.stays (h : Side D L U V R) (p : Path D L U i a j) (hs : Clean D s) :
    U.act (L.act s) i = s i := by
  rcases p.routes h.sep h.red with ⟨_,_,_,u⟩|⟨_,_,w⟩
  · rw [ctrl u,ctrl p.2.2.2.1]
  exact w hs

theorem Side.zero (h : Side D L U V R) (p : Path D L U i a j) (g : U.gate k i)
    (hs : Clean D s) : L.act s k = false := by
  have t := h.stays p hs
  rw [hit g,ctrl p.2.2.2.1] at t
  exact (by decide : ∀ x y : Bool, (x ^^ y) = x → y = false) _ _ t

theorem Side.no_target (h : Side D L U V R) (p : Path D L U i a j) :
    ¬(U.restrict D).Target i := by
  rintro ⟨k,g⟩
  have x := h.zero p g.1 (clean_pulse g.2.1)
  rw [pulse_own] at x
  contradiction

theorem Side.no_chain (h : Side D L U V R) (p : Path D L U i a j)
    (q : Path D L U k b i) : False := by
  obtain ⟨dk,_,_,f,g⟩ := q
  have x := h.zero p g (clean_pulse dk)
  rw [(pulse_other (ne f)).mpr f] at x
  contradiction

theorem Side.last (h : Side D L U V R) (p : Path D L U i a j) :
    ∃ b, ¬D b ∧ R.gate b j := by
  rcases p.routes h.sep h.red with ⟨r,_⟩|⟨r,_⟩
  · exact r
  exact ⟨_,p.2.1,r⟩

private theorem repeated (h : Side D L U V R) (p : Path D L U i a j)
    (u : U.gate i k) (v : V.gate i a) (r : R.gate a j) : V.Source j := by
  apply Classical.byContradiction
  intro n
  apply h.assigned p
  obtain ⟨_,_,_,f,g⟩ := p
  constructor
  · intro s
    rw [run,ctrl r,hit v,ctrl g,ctrl u,hit f,ctrl f]
    simp
  have same : U.act (pulse a) = R.act (pulse a) := by
    funext b
    by_cases ab : a = b
    · subst b; rw [pulse_own,pulse_own]
    rw [Bool.eq_iff_iff,pulse_other ab,pulse_other ab]
    exact ⟨fun t => (U.out_eq g t) ▸ r,fun t => (R.out_eq r t) ▸ g⟩
  have mid : V.act (U.act (pulse a)) = U.act (pulse a) := by
    funext b
    apply Classical.byContradiction
    intro e
    obtain ⟨c,t,x⟩ := changed e
    rcases pulse_two g x with y|y <;> subst c
    · exact V.separate v t
    exact n ⟨_,t⟩
  rw [run,pulse_fixed (not_source f),mid,same,inv]

private theorem fourth (h : Side D L U V R) (p : Path D L U i a j)
    (v : V.gate i a) (r : R.gate a j) (t : V.gate j k) : ¬D k := by
  intro dk
  have g := p.2.2.2.2
  have ak : a ≠ k := fun e => p.2.1 (e.symm ▸ dk)
  have off : U.act (pulse a) k = false := Bool.eq_false_iff.mpr fun e =>
    (pulse_two g e).elim (Ne.symm ak) (Ne.symm (ne t))
  have one : V.act (U.act (pulse a)) k = true := by
    rw [hit t,off,(pulse_other (ne g)).mpr g]
    rfl
  obtain ⟨b,hb,z,x⟩ := rescue h.sep p.2.2.2.1 p.2.1 dk one
  have ba : b ≠ a := fun e => ne t (R.out_eq r (e ▸ z))
  have bj : b ≠ j := fun e => hb (e.symm ▸ p.2.2.1)
  have zero : U.act (pulse a) b = false :=
    Bool.eq_false_iff.mpr fun e => (pulse_two g e).elim ba bj
  obtain ⟨c,w,y⟩ := rise x zero
  rcases pulse_two g y with e|e <;> subst c
  · exact V.separate v w
  exact ne z (V.out_eq w t)

private theorem unique_launch (h : Side D L U V R) (p : Path D L U i a j)
    (u : U.gate i k) (dk : D k) (v : V.gate i a) (r : R.gate a j)
    (q : Path D R V i b c) : False := by
  obtain ⟨di,_,dj,f,g⟩ := p
  obtain ⟨_,hb,_,x,y⟩ := q
  have ab : a ≠ b := fun e => R.separate x (e ▸ r)
  have off : U.act (L.act (pulse i)) b = false := Bool.eq_false_iff.mpr fun e => by
    rcases from_pair f g ab (ne x) e with t|e
    · exact hb ((U.out_eq u t) ▸ dk)
    exact hb (e.symm ▸ dj)
  have z := h.sep.inside (clean_pulse di) b hb
  rw [run,hit x,ctrl y,off,ctrl v,ctrl u,ctrl f,pulse_self] at z
  contradiction

/-- If the return cannot fit in the second layer, the third layer has
both positions available after projection, and no reverse return uses
the same launch or landing position. -/
theorem Side.move (h : Side D L U V R) (p : Path D L U i a j)
    (busy : (U.restrict D).Source i) :
    (V.restrict D).Idle i ∧ (V.restrict D).Idle j ∧
    (∀ b c, Path D R V i b c → False) ∧ (∀ b c, Path D R V c b j → False) := by
  obtain ⟨k,u,_,dk⟩ := busy
  rcases p.routes h.sep h.red with ⟨_,c,hc,w⟩|⟨r,v,_⟩
  · exact (hc ((U.out_eq u w) ▸ dk)).elim
  obtain ⟨z,t⟩ := repeated h p u v r
  exact ⟨restrict_idle_src v p.2.1,restrict_idle_src t (fourth h p v r t),
    fun _ _ q => unique_launch h p u dk v r q,fun _ _ q => V.separate q.2.2.2.2 t⟩

end Q1Grover.Borrowed.DirectSum
