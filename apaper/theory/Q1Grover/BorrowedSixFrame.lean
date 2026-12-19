import Q1Grover.BorrowedSixTables
import Q1Grover.BorrowedCopies
import Q1Grover.BorrowedResidueMoves

/-! Transport between the six labelled coordinates and the ambient wire
type. `Reads` specifies the action on all six coordinates at once. -/
namespace Q1Grover.Borrowed.Width.Six
open Layer
open BorrowedExample (stepBit Matching as_relation)
open Q1Grover.Borrowed.Copies (DisjointCopies parallel local_act)

variable {W : Type} {D : W → Prop} {M L U V R E : Layer W} {e : I → W}
  {a b c d : I}

structure Frame (D : W → Prop) (e : I → W) : Prop where
  inj : Function.Injective e
  data : ∀ i, D (e i)
  cover : ∀ w, D w → ∃ i, e i = w

def Reads (e : I → W) (M : Layer W) (l : Table) :=
  ∀ s, M.act s ∘ e = stepBit (s ∘ e) l

theorem liftTable (f : Frame D e) {l : Table} (h : Matching l) :
    ∃ M : Layer W, Only D M ∧ Reads e M l := by
  obtain ⟨A,_,act⟩ := as_relation l h
  have u : DisjointCopies (fun _ : Unit => e) := fun _ _ _ _ eq =>
    ⟨Subsingleton.elim _ _, f.inj eq⟩
  refine ⟨parallel u A,?_,fun s => (local_act u A s ()).trans (act _)⟩
  rintro _ _ ⟨_,i,j,_,rfl,rfl⟩
  exact ⟨f.data i,f.data j⟩

theorem read_pair (f : Frame D e) (g : M.gate (e a) (e b)) (h : M.gate (e c) (e d))
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ M.Idle (e i)) (ac : a ≠ c) :
    Reads e M [(a,b),(c,d)] := by
  have bd : b ≠ d := fun t => ac (f.inj (M.in_eq (t ▸ g) h))
  have cb : c ≠ b := fun t => M.separate g (t ▸ h)
  intro s
  funext i
  by_cases ib : i = b
  · subst i
    simp [stepBit,bd,hit g]
  by_cases id : i = d
  · subst i
    simp [stepBit,ib,cb,hit h]
  have nt : ¬M.Target (e i) := by
    rcases all i with rfl|t|rfl|t|t
    · exact not_target g
    · exact (ib t).elim
    · exact not_target h
    · exact (id t).elim
    · exact t.2
  simp [stepBit,ib,id,keep nt]

def Link (M : Layer W) (w z : W) := M.gate w z ∨ M.gate z w

theorem Link.symm {w z : W} (g : Link M w z) : Link M z w := Or.symm g

theorem Link.unique {w z t : W} (g : Link M w z) (h : Link M w t) : z = t := by
  rcases g with g|g <;> rcases h with h|h
  · exact M.out_eq g h
  · exact (M.separate h g).elim
  · exact (M.separate g h).elim
  · exact M.in_eq g h

theorem Link.active {w z : W} (g : Link M w z) : ¬M.Idle w :=
  fun t => g.elim (fun h => t.1 ⟨_,h⟩) (fun h => t.2 ⟨_,h⟩)

theorem Link.ne {w z : W} (g : Link M w z) : w ≠ z :=
  g.elim Layer.ne (fun h => (Layer.ne h).symm)

theorem read_dirs (f : Frame D e) (r s : Bool)
    (g : M.gate (e (dir r a b).1) (e (dir r a b).2))
    (h : M.gate (e (dir s c d).1) (e (dir s c d).2))
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ M.Idle (e i))
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Reads e M [dir r a b,dir s c d] := by
  cases r <;> cases s <;> apply read_pair f g h <;>
    first | exact ac | exact ad | exact bc | exact bd | (intro i; specialize all i; tauto)

theorem read_links (f : Frame D e) (g : Link M (e a) (e b)) (h : Link M (e c) (e d))
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ M.Idle (e i))
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ∃ r s, Reads e M [dir r a b,dir s c d] := by
  rcases g with g|g <;> rcases h with h|h
  · exact ⟨_,_,read_dirs f false false g h all ac ad bc bd⟩
  · exact ⟨_,_,read_dirs f false true g h all ac ad bc bd⟩
  · exact ⟨_,_,read_dirs f true false g h all ac ad bc bd⟩
  · exact ⟨_,_,read_dirs f true true g h all ac ad bc bd⟩

/-- Once the first pair is fixed, the other two active wires must pair. -/
theorem read_outer (f : Frame D e) (only : Only D M)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ M.Idle (e i))
    (ha : ¬M.Idle (e a)) (hb : ¬M.Idle (e b)) (hc : ¬M.Idle (e c))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ s, Reads e M (outer a b c d s) := by
  have peer (i : I) (hi : ¬M.Idle (e i)) :
      ∃ j, Link M (e i) (e j) ∧ (j = a ∨ j = b ∨ j = c ∨ j = d) := by
    have ex : ∃ w, D w ∧ Link M (e i) w := by
      by_contra h
      exact hi ⟨fun ⟨w,g⟩ => h ⟨w,(only g).2,.inl g⟩,fun ⟨w,g⟩ => h ⟨w,(only g).1,.inr g⟩⟩
    obtain ⟨w,dw,t⟩ := ex
    obtain ⟨j,rfl⟩ := f.cover _ dw
    refine ⟨j,t,?_⟩
    have := all j
    have := t.symm.active
    tauto
  have rest {i j k : I} (g : Link M (e a) (e i)) (hj : ¬M.Idle (e j))
      (ja : j ≠ a) (ji : j ≠ i)
      (perm : ∀ z : I, z = a ∨ z = b ∨ z = c ∨ z = d →
        z = a ∨ z = i ∨ z = j ∨ z = k) : Link M (e j) (e k) := by
    obtain ⟨z,t,h⟩ := peer _ hj
    rcases perm z h with rfl|rfl|rfl|rfl
    · exact (ji (f.inj (t.symm.unique g))).elim
    · exact (ja (f.inj (t.symm.unique g.symm))).elim
    · exact (t.ne rfl).elim
    exact t
  obtain ⟨z,g,h⟩ := peer a ha
  rcases h with rfl|rfl|rfl|rfl
  · exact (g.ne rfl).elim
  · have t := rest (k := d) g hc ac.symm bc.symm (fun _ h => h)
    obtain ⟨x,y,u⟩ := read_links f g t all ac ad bc bd
    exact ⟨(2,x,y),u⟩
  · have t := rest (k := d) g hb ab.symm bc (by intro i h; tauto)
    obtain ⟨x,y,u⟩ := read_links f g t (by intro i; specialize all i; tauto) ab ad bc.symm cd
    exact ⟨(0,x,y),u⟩
  · have t := rest (k := c) g hb ab.symm bd (by intro i h; tauto)
    obtain ⟨x,y,u⟩ := read_links f g t (by intro i; specialize all i; tauto) ab ac bd.symm cd.symm
    exact ⟨(1,x,y),u⟩

theorem resynthesize (f : Frame D e) (l : Only D L) (u : Only D U) (v : Only D V)
    (r : Only D R) (x : Only D E) {t swap : Bool} {s z : Side}
    (hl : Reads e L (left s)) (hu : Reads e U (front t)) (he : Reads e E (extra t))
    (hv : Reads e V (back t swap)) (hr : Reads e R (right z)) :
    ∃ P Q S T, Only D P ∧ Only D Q ∧ Only D S ∧ Only D T ∧
      ∀ w, R.act (V.act (E.act (U.act (L.act w)))) = run P Q S T w := by
  obtain ⟨w,a,b,c,d,eq⟩ := synthesis t swap s z
  obtain ⟨P,p,hp⟩ := liftTable f a
  obtain ⟨Q,q,hq⟩ := liftTable f b
  obtain ⟨S,i,hs⟩ := liftTable f c
  obtain ⟨T,j,ht⟩ := liftTable f d
  refine ⟨_,_,_,_,p,q,i,j,?_⟩
  intro st
  have localEq : R.act (V.act (E.act (U.act (L.act st)))) ∘ e = run P Q S T st ∘ e := by
    rw [run,hr,hv,he,hu,hl,ht,hs,hq,hp]
    exact (eq (st ∘ e)).symm
  funext k
  by_cases dk : D k
  · obtain ⟨a,rfl⟩ := f.cover _ dk
    exact congrFun localEq a
  rw [run,r.outside dk,v.outside dk,x.outside dk,u.outside dk,l.outside dk,
    j.outside dk,i.outside dk,q.outside dk,p.outside dk]

end Q1Grover.Borrowed.Width.Six
