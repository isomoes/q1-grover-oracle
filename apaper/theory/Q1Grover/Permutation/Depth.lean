import Q1Grover.Permutation.Ends
import Q1Grover.Permutation.Upper

/-! Exact depth for coordinate permutations, including any number of
additional fixed points. Wire labels at input and output are fixed. -/

namespace Q1Grover.Borrowed.Permutation
open Layer Minimum

variable {W : Type} {n b : Nat}

/-- A nonidentity permutation needs at least three layers. -/
theorem two_identity (A B : Layer W) (p : Equiv.Perm W)
    (act : ∀ x, B.act (A.act x) = x ∘ p) : ∀ i, p i = i := by
  have fixed (i) (u : ¬ B.Target i) : p i = i := by
    by_contra e
    have t := congrFun (act (pulse i)) i
    rw [keep u,pulse_own,Function.comp_apply,pulse_ne (Ne.symm e)] at t
    contradiction
  intro i
  by_cases t : B.Target i
  · obtain ⟨j,g⟩ := t
    have v := congrFun (act (pulse i)) j
    rw [ctrl g,Function.comp_apply,fixed j (not_target g),pulse_ne (ne g).symm] at v
    by_contra n
    have u := congrFun (act (pulse i)) i
    rw [hit g,pulse_own,v,Function.comp_apply,pulse_ne (Ne.symm n)] at u
    contradiction
  exact fixed i t

/-- Five matchings realizing a coordinate permutation force all cycles
to have length at most two. The layers are listed in execution order. -/
theorem five_involutive (A B C E D : Layer W) (p : Equiv.Perm W)
    (act : ∀ x, D.act (E.act (C.act (B.act (A.act x)))) = x ∘ p) :
    Function.Involutive p := by
  have m : Meets A B C D E p := by
    intro x
    rw [← act x,Layer.inv,Layer.inv]
  obtain ⟨U,s,r,hs,ms,f⟩ := strip A B
  obtain ⟨V,t,u,ht,mt,g⟩ := strip D E
  let q := (t.trans p).trans s
  have e : Meets A U C D V q := by
    intro x
    have z := m (x ∘ s)
    rw [f,g,show (x ∘ s) ∘ s = x by funext i; exact congrArg x (hs i)] at z
    exact z
  have h := e.cut r u
  have rev := e.reverse.cut u r
  have eq : q.symm = q := by
    apply Equiv.ext
    intro i
    exact q.injective ((q.apply_symm_apply i).trans (h.involutive i).symm)
  rw [eq] at rev
  have result := h.restore rev hs ht ms mt
  have undo : (fun i => s (q (t i))) = (p : W → W) := by
    funext i
    change s (s (p (t (t i)))) = p i
    rw [hs _,ht i]
  rw [undo] at result
  exact result

private def extend (p : Equiv.Perm (Fin n)) (b : Nat) :=
  Equiv.sumCongr p (Equiv.refl (Fin b))

private theorem extends_act (p : Equiv.Perm (Fin n)) (x : State (Fin n ⊕ Fin b)) :
    Sum.elim ((x ∘ Sum.inl) ∘ p) (x ∘ Sum.inr) = x ∘ extend p b := by
  funext i
  cases i <;> rfl

theorem two (p : Equiv.Perm (Fin n)) (h : Within (fun x => x ∘ p) b 2) :
    ∀ i, p i = i := by
  obtain ⟨ls,t,act⟩ := h.padded
  match ls with
  | [A,B] =>
    have r := two_identity A B (extend p b) fun x => (act x).trans (extends_act p x)
    exact fun i => Sum.inl.inj (r (.inl i))
  | [] | [_] | _::_::_::_ => simp at t

theorem five (p : Equiv.Perm (Fin n)) (h : Within (fun x => x ∘ p) b 5) :
    Function.Involutive p := by
  obtain ⟨A,B,C,E,D,act⟩ := within_five.mp h
  have r := five_involutive A B C E D (extend p b) fun x => (act x).trans (extends_act p x)
  exact fun i => Sum.inl.inj (r (.inl i))

theorem classification (p : Equiv.Perm (Fin n)) (b d : Nat) :
    Within (fun x => x ∘ p) b d ↔
      (∀ i, p i = i) ∨ (3 ≤ d ∧ Function.Involutive p) ∨ 6 ≤ d := by
  constructor
  · intro h
    by_cases early : d ≤ 2
    · exact .inl (two p (h.mono early))
    by_cases late : 6 ≤ d
    · exact .inr (.inr late)
    exact .inr (.inl ⟨by omega,five p (h.mono (by omega))⟩)
  rintro (e|⟨le,inv⟩|le)
  · apply Plain.within
    exact ⟨[],Nat.zero_le _,fun x => funext fun i => congrArg x (e i).symm⟩
  · exact ((three p inv).mono le).within b
  exact ((six p).mono le).within b

def depth (p : Equiv.Perm (Fin n)) : Nat :=
  if ∀ i, p i = i then 0 else if ∀ i, p (p i) = i then 3 else 6

theorem exact_depth (p : Equiv.Perm (Fin n)) (b d : Nat) :
    Within (fun x => x ∘ p) b d ↔ depth p ≤ d := by
  rw [classification,depth]
  unfold Function.Involutive
  by_cases e : ∀ i, p i = i
  · rw [if_pos e]
    exact ⟨fun _ => Nat.zero_le _,fun _ => .inl e⟩
  rw [if_neg e,or_iff_right e]
  by_cases h : ∀ i, p (p i) = i
  · rw [if_pos h,and_iff_left h]
    omega
  rw [if_neg h,or_iff_right (fun z => h z.2)]

theorem stable (p : Equiv.Perm (Fin n)) (b d : Nat) :
    Within (fun x => x ∘ p) b d ↔ Plain (fun x => x ∘ p) d := by
  rw [← zero_iff,exact_depth,exact_depth]

end Q1Grover.Borrowed.Permutation
