import Q1Grover.BorrowedTableCost

/-! Certify the same paths across multiple admissible outer matchings. -/
namespace Q1Grover.Borrowed.Probe

variable {n k : Nat} {b z : Board n} {l r : Profile n}
  {W : Type} {e : Fin n → W} {L U V R : Layer W}

def clash (d : Nat) (b : Board n) (l r : Profile n) (i j a : Fin n) : Bool :=
  onlyPair d b l r i (.src i) (.src i) && onlyPair d b l r j (.dst i) (.dst a)

/-- The return path at `i` occupies its input in `L` and its output in `U`,
excluding both ways of supplying `j` from `i`. -/
theorem clash_false {d : Nat} {i j a : Fin n} (obs : Local b e L U V R l r z)
    (h : clash d b l r i j a = true) : False := by
  simp only [clash,Bool.and_eq_true] at h
  obtain ⟨hi,hj⟩ := h
  rcases (forced_pair obs hi).1 with ⟨w,out,uw,wl⟩ | ⟨g,_⟩
  · rcases (forced_pair obs hj).1 with ⟨_,_,g,_⟩ | ⟨g,_⟩
    · exact L.separate wl g
    exact out ⟨j,U.out_eq g uw⟩
  exact U.separate g g

structure Paths (n k : Nat) where
  x : Fin k → Fin n
  y : Fin k → Fin n
  p : Fin k → Fin n
  q : Fin k → Fin n
  i : Fin n
  j : Fin n
  a : Fin n
  depth : Nat

namespace Paths

def accept (c : Paths n k) (b : Board n) (l r : Profile n) : Bool :=
  !meets b l r || !(sites.all (possible c.depth b l r)) ||
    clash c.depth b l r c.i c.j c.a ||
    (List.finRange k).all fun t => checkPath c.depth b l r (c.x t) (c.y t) (c.p t) (c.q t)

theorem fixed (c : Paths n k) (inj : Function.Injective e) (obs : Local b e L U V R l r z)
    (ok : c.accept b l r = true) (t : Fin k) :
    Fixed e L U V R (c.x t) (c.y t) (c.p t) (c.q t) := by
  have compatible : meets b l r = true := List.all_eq_true.mpr fun i _ =>
    meet (known_covers _) (known_covers _) (obs.front i) (obs.back i)
  have all : sites.all (possible c.depth b l r) = true :=
    List.all_eq_true.mpr fun i _ => possible_of c.depth obs i
  simp only [accept,compatible,all,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with bad | paths
  · exact (clash_false obs bad).elim
  exact fixed_of inj obs (List.all_eq_true.mp paths t (List.mem_finRange t))

theorem costBlock {m d : Fin n → Nat} (c : Paths n k) (distinct : Function.Injective c.x)
    (valid : ∀ {W : Type} {e : Fin n → W} {L U V R : Layer W} {l r : Profile n} {z : Board n},
      Local (finish m d) e L U V R l r z → c.accept (finish m d) l r = true)
    (l u v r : BorrowedExample.Layer (n+k)) (test : Table.Checks (k := k) m d l u v r) :
    Combine.CostBlock n k (l.length + u.length + v.length + r.length) := by
  obtain ⟨F,model,cost⟩ := Table.realize_cost m d l u v r test
  refine ⟨Fin n,inferInstance,F,Fintype.card_fin n,
    ⟨model.zero,model.nontrivial,cost.four,?_⟩,cost⟩
  intro W e L U V R inj act pres
  obtain ⟨left,right,z,obs⟩ := observe model inj act pres
  obtain ⟨a,ha,all⟩ := isolated inj pres distinct (c.fixed inj obs (valid obs))
  refine ⟨a,ha,fun i => ?_⟩
  obtain ⟨out,g,_,_,_,row,col⟩ := all i
  exact ⟨out,⟨_,.inl g⟩,row,col⟩

end Paths
end Q1Grover.Borrowed.Probe
