import Q1Grover.BorrowedSixFrame

/-! Each relay has a partner on each side. Label the two U partners
4 and 5; then the V partners are the same two wires in some order. -/
namespace Q1Grover.Borrowed.Width.Six
open Layer Classical

variable {W : Type} {D : W → Prop} {L U V R A B E : Layer W}
  {x y p q z w : W} {t : Bool}

def Arrow (M : Layer W) (t : Bool) (x y : W) :=
  if t then M.gate y x else M.gate x y

theorem Arrow.link (g : Arrow E t x y) : Link E x y := by
  cases t
  · exact .inl g
  · exact .inr g

def RelayEdge (A B : Layer W) (t : Bool) (x y : W) :=
  if t then B.gate y x else A.gate x y

theorem RelayEdge.rev (g : RelayEdge A B t x y) : RelayEdge B A (!t) y x := by
  cases t <;> exact g

structure Half (D : W → Prop) (L U A B : Layer W) (t : Bool) (x y p : W) : Prop where
  gate : Arrow U t x p
  data : D p
  idleA : A.Idle p
  idleB : B.Idle p
  free : L.Idle x
  busy : ¬L.Idle y
  middle : U.Idle y
  outer : ¬L.Idle p

theorem half [Fintype W] (m : Best D L U V R A B) (f : Form D L U V R A B)
    (g : RelayEdge A B t x y) : ∃ p, Half D L U A B t x y p := by
  cases t
  · change A.gate x y at g
    obtain ⟨p,u⟩ := Minimal.occupiedA m.minimal f g
    exact ⟨p,u,(f.u u).2,
      ⟨fun ⟨_,a⟩ => (f.front.left a).1 ⟨_,u⟩,fun ⟨_,a⟩ => (f.front.left a).2.2 ⟨_,u⟩⟩,
      ⟨fun ⟨_,b⟩ => (f.front.right b).1.2 ⟨_,u⟩,fun ⟨_,b⟩ => Minimal.noBridge m.minimal f g b u⟩,
      (f.outerA g).1,m.leftA f g,(f.front.left g).2,(m.partnerA f g u).1⟩
  · change B.gate y x at g
    obtain ⟨p,u⟩ := Minimal.occupiedB m.minimal f g
    exact ⟨p,u,(f.u u).1,
      ⟨fun ⟨_,a⟩ => Minimal.noBridge m.minimal f a g u,fun ⟨_,a⟩ => (f.front.left a).2.1 ⟨_,u⟩⟩,
      ⟨fun ⟨_,b⟩ => (f.front.right b).1.1 ⟨_,u⟩,fun ⟨_,b⟩ => (f.front.right b).2 ⟨_,u⟩⟩,
      (f.outerB g).2,m.leftB f g,(f.front.right g).1,(m.partnerB f g u).1⟩

theorem Half.idle (g : Half D L U A B t x y p) (h : A.Apart B) :
    (A.join B h).Idle p := by
  constructor
  · rintro ⟨_,a|b⟩
    · exact g.idleA.1 ⟨_,a⟩
    · exact g.idleB.1 ⟨_,b⟩
  · rintro ⟨_,a|b⟩
    · exact g.idleA.2 ⟨_,a⟩
    · exact g.idleB.2 ⟨_,b⟩

theorem Half.idleRev (g : Half D L U B A t x y p) (h : A.Apart B) :
    (A.join B h).Idle p := by
  constructor
  · rintro ⟨_,a|b⟩
    · exact g.idleB.1 ⟨_,a⟩
    · exact g.idleA.1 ⟨_,b⟩
  · rintro ⟨_,a|b⟩
    · exact g.idleB.2 ⟨_,a⟩
    · exact g.idleA.2 ⟨_,b⟩

def coords (a b c d u v : W) (i : I) : W :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => u | _ => v

theorem distinct (g : Link E x y) (h : Link E z w) (xz : x ≠ z) (xp : E.Idle p)
    (xq : E.Idle q) (pq : p ≠ q) (xw : x ≠ w) :
    Function.Injective (coords x z y w p q) := by
  have xy := g.ne
  have zw := h.ne
  have zy : z ≠ y := by rintro rfl; exact xw (g.symm.unique h)
  have yw : y ≠ w := by rintro rfl; exact xz (g.symm.unique h.symm)
  have a : x ≠ p := fun eq => g.active (eq.symm ▸ xp)
  have b : z ≠ p := fun eq => h.active (eq.symm ▸ xp)
  have c : y ≠ p := fun eq => g.symm.active (eq.symm ▸ xp)
  have d : w ≠ p := fun eq => h.symm.active (eq.symm ▸ xp)
  have e : x ≠ q := fun eq => g.active (eq.symm ▸ xq)
  have f : z ≠ q := fun eq => h.active (eq.symm ▸ xq)
  have i : y ≠ q := fun eq => g.symm.active (eq.symm ▸ xq)
  have j : w ≠ q := fun eq => h.symm.active (eq.symm ▸ xq)
  intro r s eq
  fin_cases r <;> fin_cases s <;> first | rfl | (simp [coords] at eq; grind)

theorem frame [Fintype W] (n : dataCount D = 6) (g : Function.Injective (coords x z y w p q))
    (a : D x) (b : D z) (c : D y) (d : D w) (u : D p) (v : D q) :
    Frame D (coords x z y w p q) := by
  have all (i : I) : D (coords x z y w p q i) := by
    fin_cases i <;> simp [coords,a,b,c,d,u,v]
  refine ⟨g,all,?_⟩
  have eq : Finset.univ.image (coords x z y w p q) = Finset.univ.filter D := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,all j⟩
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h => g h)]
    simpa [I,dataCount] using n.le
  intro i hi
  have t : i ∈ Finset.univ.filter D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [← eq] at t
  simpa using t

theorem partners {a b : W} (f : Frame D (coords x z y w p q))
    (g : Link E x y) (h : Link E z w) (da : D a) (db : D b)
    (ia : E.Idle a) (ib : E.Idle b) (ab : a ≠ b) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have pair {t} (dt : D t) (it : E.Idle t) : t = p ∨ t = q := by
    obtain ⟨i,rfl⟩ := f.cover t dt
    fin_cases i
    · exact (g.active it).elim
    · exact (h.active it).elim
    · exact (g.symm.active it).elim
    · exact (h.symm.active it).elim
    · exact .inl rfl
    · exact .inr rfl
  rcases pair da ia with rfl|rfl <;> rcases pair db ib with rfl|rfl <;> simp_all

end Q1Grover.Borrowed.Width.Six
