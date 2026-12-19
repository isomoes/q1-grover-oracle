import Q1Grover.DirectSum.Move
import Q1Grover.BorrowedSchedule

/-! Replace all two-step returns by direct edges and compare the
projections of the two halves at the central cut. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer
variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j k a : W} {s : State W}

namespace Side
variable (h : Side D L U V R) (t : Side D R V U L)

def direct (h : Side D L U V R) : Layer W where
  gate i j := ∃ a, Path D L U i a j
  out_eq := by
    rintro i j k ⟨a,_,_,_,f,g⟩ ⟨b,_,_,_,r,q⟩
    obtain rfl := L.out_eq f r
    exact U.out_eq g q
  in_eq := by
    rintro i j k ⟨a,_,_,_,f,g⟩ ⟨b,_,_,_,r,q⟩
    obtain rfl := U.in_eq g q
    exact L.in_eq f r
  separate := by
    rintro _ _ _ ⟨_,p⟩ ⟨_,q⟩
    exact h.no_chain q p

theorem only (h : Side D L U V R) : Only D h.direct :=
  fun _ _ ⟨_,p⟩ => ⟨p.1,p.2.2.1⟩

theorem disjoint_roles {h : Side D L U V R} {t : Side D R V U L}
    (p : h.direct.gate i j) (q : t.direct.gate j k) : False := by
  obtain ⟨_,w⟩ := p
  obtain ⟨_,z⟩ := q
  obtain ⟨_,_,r⟩ := h.last w
  exact R.separate r z.2.2.2.1

def shift (h : Side D L U V R) := h.direct.filter fun i _ => (U.restrict D).Source i
def stay (h : Side D L U V R) := h.direct.filter fun i _ => ¬(U.restrict D).Source i

theorem fit (h : Side D L U V R) : (U.restrict D).Apart h.stay := by
  rintro i j ⟨⟨a,p⟩,n⟩
  exact ⟨⟨n,h.no_target p⟩,restrict_idle_dst p.2.2.2.2 p.2.1⟩

theorem free (h : Side D L U V R) : (V.restrict D).Apart h.shift := by
  rintro i j ⟨⟨a,p⟩,n⟩
  have ok := h.move p n
  exact ⟨ok.1,ok.2.1⟩

theorem apart (h : Side D L U V R) (t : Side D R V U L) :
    t.direct.Apart h.shift := by
  rintro i j ⟨⟨a,p⟩,n⟩
  have ok := (h.move p n).2.2
  exact ⟨⟨fun ⟨_,_,x⟩ => ok.1 _ _ x,
    fun ⟨_,x⟩ => disjoint_roles (h := t) (t := h) x ⟨a,p⟩⟩,
    ⟨fun ⟨_,x⟩ => disjoint_roles (h := h) (t := t) ⟨a,p⟩ x,
    fun ⟨_,_,x⟩ => ok.2 _ _ x⟩⟩

private theorem untouched (hs : Clean D s) (ha : ¬D a)
    (no : ¬∃ i, D i ∧ L.gate i a) : L.act s a = false := by
  cases e : L.act s a
  · rfl
  obtain ⟨i,g,u⟩ := rise e (hs a ha)
  rw [hs i (fun di => no ⟨i,di,g⟩)] at u
  contradiction

theorem half (h : Side D L U V R) (hs : Clean D s) :
    Agree D (U.act (L.act s))
      (h.direct.act ((U.restrict D).act ((L.restrict D).act s))) := by
  have same := L.restrict_agree hs
  intro j dj
  by_cases ht : U.Target j
  · obtain ⟨a,g⟩ := ht
    rw [hit g]
    by_cases da : D a
    · have no : ¬h.direct.Target j := by
        rintro ⟨_,b,_,hb,_,_,t⟩
        exact hb ((U.in_eq g t) ▸ da)
      have du : (U.restrict D).gate a j := ⟨g,da,dj⟩
      rw [keep no,hit du,same _ dj,same _ da]
    have idle := (restrict_idle_dst g da).2
    by_cases ex : ∃ i, D i ∧ L.gate i a
    · obtain ⟨i,di,f⟩ := ex
      have p : Path D L U i a j := ⟨di,da,dj,f,g⟩
      have path : h.direct.gate i j := ⟨a,p⟩
      rw [hit path,keep idle,keep (h.no_target p),keep (restrict_idle_src f da).2,
        same _ dj,hit f,hs _ da]
      simp
    have no : ¬h.direct.Target j := by
      rintro ⟨i,b,di,_,_,f,t⟩
      exact ex ⟨i,di,(U.in_eq t g) ▸ f⟩
    rw [keep no,keep idle,same _ dj,untouched hs da ex]
    simp
  have no : ¬h.direct.Target j := fun ⟨_,_,p⟩ => ht ⟨_,p.2.2.2.2⟩
  have bare : ¬(U.restrict D).Target j := fun ⟨_,g⟩ => ht ⟨_,g.1⟩
  rw [keep no,keep ht,keep bare,same _ dj]

theorem project (h : Side D L U V R) (t : Side D R V U L)
    (ind : Independent D (run L U V R)) (s : State W) :
    Agree D (run L U V R s) ((R.restrict D).act ((V.restrict D).act
      (t.direct.act (h.direct.act ((U.restrict D).act ((L.restrict D).act s)))))) := by
  classical
  let x : State W := fun i => if D i then s i else false
  have clean : Clean D x := fun i z => by simp [x,z]
  have same : Agree D x s := fun i d => by simp [x,d]
  have back := t.half (h.sep.inside clean)
  simp only [run,inv] at back
  have front := (h.half clean).trans (h.only.agree
    ((restrict_only D U).agree ((restrict_only D L).agree same)))
  have cut := t.only.agree (back.symm.trans front)
  have fin := (restrict_only D R).agree ((restrict_only D V).agree cut)
  simp only [inv] at fin
  exact (ind same).symm.trans fin

end Side
end Q1Grover.Borrowed.DirectSum
