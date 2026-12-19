import Q1Grover.BorrowedProbeOuter
import Q1Grover.BorrowedProbeObservation

/-! From two forced local changes to an isolated external identity wire.
The ambient circuit is only required to preserve the specified block. -/
namespace Q1Grover.Borrowed.Probe
open Port Layer

variable {n k : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {x y p q : Fin n} {b z : Board n} {l r : Profile n}

structure Fixed (e : Fin n → W) (L U V R : Layer W) (x y p q : Fin n) : Prop where
  front : U.gate (e x) (e p)
  back : V.gate (e q) (e y)
  forward : Pass e L U x y
  reverse : Pass e V R x y

def checkPath (d : Nat) (b : Board n) (l r : Profile n) (x y p q : Fin n) :=
  l p != free && r q != free && p != y && q != x &&
    onlyPair d b l r x (src p) (src y) && onlyPair d b l r y (dst x) (dst q)

theorem fixed_of {d : Nat} (inj : Function.Injective e) (obs : Local b e L U V R l r z)
    (h : checkPath d b l r x y p q = true) : Fixed e L U V R x y p q := by
  simp only [checkPath,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨lp,rq⟩,py⟩,qx⟩,hx⟩,hy⟩ := h
  obtain ⟨xp,xy⟩ := forced_pair obs hx
  obtain ⟨yx,yq⟩ := forced_pair obs hy
  have front : U.gate (e x) (e p) := by
    rcases xp with g|⟨g,_⟩
    · exact (lp (pass_last obs.left g)).elim
    exact g
  have back : V.gate (e q) (e y) := by
    rcases yq with g|⟨g,_⟩
    · exact (rq (pass_first obs.right g)).elim
    exact g
  refine ⟨front,back,?_,?_⟩
  · rcases yx with g|⟨g,_⟩
    · exact g
    exact (py (inj (U.out_eq front g))).elim
  rcases xy with g|⟨g,_⟩
  · exact g
  exact (qx (inj (V.in_eq back g))).elim

private theorem pulse_edge {u v : W} (g : L.gate u v) :
    L.act (pulse u) = addBits (pulse u) (pulse v) := by
  funext i
  by_cases vi : v = i
  · subst i
    rw [hit g,addBits,pulse_self,pulse_self]
  rw [addBits,pulse_ne vi,Bool.xor_false]
  by_cases ui : u = i
  · subst i; exact ctrl g _
  rw [pulse_ne ui]
  exact Bool.eq_false_iff.mpr fun h => vi (L.out_eq g ((pulse_other ui).mp h))

/-- A pulse at x reaches just one exterior line at the midpoint. The two
paths identified independently must therefore use the same wire. -/
theorem Fixed.paired (h : Fixed e L U V R x y p q)
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t))
    {a c : W} (lg : L.gate (e x) a) (ug : U.gate a (e y))
    (vg : V.gate (e x) c) (rg : R.gate c (e y)) (out : ¬inside e c) :
    a = c := by
  have neq (j : Fin n) : e j ≠ c := fun eq => out ⟨j,eq⟩
  have clean : Clean (inside e) (pulse (e x)) :=
    fun w hw => pulse_ne fun eq => hw ⟨_,eq⟩
  have atEnd := pres _ clean c out
  rw [run,ctrl rg,hit vg,ctrl h.front,ctrl lg,pulse_self,pulse_edge lg,
    act_addBits,pulse_edge h.front,pulse_edge ug] at atEnd
  by_contra diff
  simp [addBits,pulse_ne (neq _),pulse_ne diff] at atEnd

theorem isolated (inj : Function.Injective e)
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t))
    {x y p q : Fin k → Fin n} (distinct : Function.Injective x)
    (h : ∀ i, Fixed e L U V R (x i) (y i) (p i) (q i)) :
    ∃ a : Fin k → W, Function.Injective a ∧ ∀ i, ¬inside e (a i) ∧
      L.gate (e (x i)) (a i) ∧ U.gate (a i) (e (y i)) ∧
      V.gate (e (x i)) (a i) ∧ R.gate (a i) (e (y i)) ∧
      (∀ s, run L U V R s (a i) = s (a i)) ∧ run L U V R (pulse (a i)) = pulse (a i) := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun i => (h i).forward
  refine ⟨a,?_,?_⟩
  · intro i j eq
    have g := (ha i).2.1
    rw [eq] at g
    exact distinct (inj (L.in_eq g (ha j).2.1))
  intro i
  obtain ⟨outside,lg,ug⟩ := ha i
  obtain ⟨c,oc,vg,rg⟩ := (h i).reverse
  have same := (h i).paired pres lg ug vg rg oc
  subst c
  refine ⟨outside,lg,ug,vg,rg,?_,?_⟩
  · intro s
    rw [run,ctrl rg,hit vg,ctrl ug,ctrl (h i).front,hit lg,ctrl lg]
    simp
  rw [run,pulse_fixed (not_source lg),pulse_edge ug,act_addBits,
    pulse_fixed (not_source vg),pulse_fixed (not_source (h i).back),← pulse_edge rg,inv]

end Q1Grover.Borrowed.Probe
