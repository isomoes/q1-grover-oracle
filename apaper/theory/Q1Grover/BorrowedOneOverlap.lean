import Q1Grover.BorrowedOneMoves

namespace Q1Grover.Borrowed.One
open Layer Width Small GateBound Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {x y p : W}

def Hard (D : W → Prop) (L U V R A : Layer W) : Prop :=
  Block D (L.cost + U.cost + V.cost + R.cost + 4)
    (fun s => R.act (V.act (A.act (U.act (L.act s)))))

omit [Fintype W] in
private theorem dualIdle : L.dual.Idle x ↔ L.Idle x := and_comm

private theorem dualBusy (M : Layer W) : busy M.dual = busy M := by
  ext i
  rw [mem_busy,mem_busy,dualIdle]

private theorem dualCost (M : Layer W) : M.dual.cost = M.cost := by
  have eq := congrArg Finset.card (dualBusy M)
  rw [busy_card,busy_card] at eq
  omega

omit [Fintype W] in
private theorem dualOnly (h : Only D L) : Only D L.dual :=
  fun _ _ g => (h g).symm

omit [Fintype W] in
private theorem coeff (M : Layer W) {f : State W → Bool} (h : LinearBit f) :
    M.act (f ∘ pulse) = (f ∘ M.dual.act) ∘ pulse := M.dual.dual_coeff h

/-- Transport a putative replacement back by transposition. -/
private theorem Hard.transpose (h : Hard D L U V R A) :
    Hard D R.dual V.dual U.dual L.dual A.dual := by
  intro X Y Z T l u v r c eq
  apply h (dualOnly r) (dualOnly v) (dualOnly u) (dualOnly l)
  · simp only [dualCost] at c ⊢
    omega
  intro s
  obtain ⟨f,hf,rfl,_⟩ := outside_form (D := fun _ => False) s (by simp)
  rw [run_dual_coeff T Z Y X hf]
  have step := congrArg (fun G : State W → State W => (f ∘ G) ∘ pulse) (funext eq)
  dsimp only
  rw [← step,coeff L hf,coeff U (hf.pre _),coeff A ((hf.pre _).pre _),
    coeff V (((hf.pre _).pre _).pre _),coeff R ((((hf.pre _).pre _).pre _).pre _)]
  rfl

private theorem Hard.left (h : Hard D L U V R A) (l : Only D L) (u : Only D U)
    (v : Only D V) (r : Only D R) (a : Only D A) (e : Single A x y)
    (g : U.gate x p) (lx : L.Idle x) (uy : U.Idle y) (vx : V.Idle x)
    (ly : ¬L.Idle y) (lp : ¬L.Idle p) (vy : ¬V.Idle y) :
    4 ≤ (busy L ∩ (busy U ∪ busy V)).card := by
  have yp : y ≠ p := fun eq => uy.2 ⟨_,eq.symm ▸ g⟩
  have xy := ne e.gate
  have fork : Fork D L (del U x) V R x y p := by
    refine ⟨l,u.filter _,v,r,(a e.gate).1,(a e.gate).2,(u g).2,xy,ne g,yp,lx,
      (freed g).1,dropIdle _ uy,(freed g).2,vx,?_⟩
    intro X Y Z T i j k m c eq
    apply h i j k m (by rw [delCost g]; omega)
    intro s
    have same : A.act = (single x y xy).act := by
      funext t b
      rw [e.act,(atom xy).act]
    rw [← eq]
    dsimp only
    rw [peel g,same,(atom xy).slide
      (fun ⟨_,b⟩ => ne g b.2) (fun ⟨_,b⟩ => xy b.1.symm)]
  exact fork.overlap ly lp vy (fun i => i.2 ⟨_,g⟩) (fun _ => dropIdle _)

private theorem Hard.distinct (h : Hard D L U V R A) (l : Only D L) (u : Only D U)
    (v : Only D V) (r : Only D R) (e : Single A x y) (g : U.gate x p)
    (b : V.gate p y) (uy : U.Idle y) (vx : V.Idle x) : False := by
  have z := space (ne b) (freed g).2 (dropIdle x uy)
  have w := space (ne g) (dropIdle p vx) (freed b).1
  have ud : Only D (del U x) := u.filter _
  have vd : Only D (del V p) := v.filter _
  apply h l (ud.join (h := z) (oneOnly _ (v b))) (vd.join (h := w) (oneOnly _ (u g))) r
  · rw [addCost,addCost,delCost g,delCost b]; omega
  intro s
  dsimp only
  rw [run,peel g,peel' b,shared (atom _) e (atom _),join_act,apartAct w,join_act]

theorem overlaps (m : Tight D L U V R A B) (f : Form D L U V R A B)
    (one : A.cost + B.cost = 1) (pos : 0 < A.cost)
    (no : Block D (L.cost + U.cost + V.cost + R.cost + 4) (full L U V R A B)) :
    2 ≤ (busy U ∩ busy V).card ∧
    4 ≤ (busy L ∩ (busy U ∪ busy V)).card ∧
    4 ≤ (busy R ∩ (busy U ∪ busy V)).card := by
  obtain ⟨⟨x,y⟩,a⟩ := Finset.card_pos.mp pos
  have e : A.gate x y := mem_edges.mp a
  have s := single_of_cost (by omega : A.cost ≤ 1) e
  have h : Hard D L U V R A := by
    intro X Y Z T i j k t c eq
    apply no i j k t c
    intro w
    rw [full,run,zero_act (by omega : B.cost = 0)]
    exact eq w
  obtain ⟨p,g⟩ := Minimal.occupiedA m.minimal f e
  obtain ⟨q,b⟩ := Minimal.occupiedB (Tight.minimal m.rev) f.rev e
  have uy := (f.front.left e).2
  have vx := (f.back.right e).1
  have pq : p ≠ q := fun eq => h.distinct f.l f.u f.v f.r s g (eq.symm ▸ b) uy vx
  have sub : ({p,q} : Finset W) ⊆ busy U ∩ busy V := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_inter,mem_busy,mem_busy]
    rcases hi with rfl|rfl
    · exact ⟨fun t => t.2 ⟨_,g⟩,m.partnerAV f e g⟩
    · exact ⟨Tight.partnerBV m.rev f.rev e b,fun t => t.1 ⟨_,b⟩⟩
  refine ⟨by simpa [pq] using Finset.card_le_card sub,
    h.left f.l f.u f.v f.r f.a s g (f.outerA e).1 uy vx
      (m.leftA f e) (m.partnerA f e g) (fun t => t.2 ⟨_,b⟩),?_⟩
  have sd : Single A.dual y x := ⟨e,fun _ _ t => (s.uniq t).symm⟩
  have back := Hard.left h.transpose (dualOnly f.r) (dualOnly f.v) (dualOnly f.u)
    (dualOnly f.l) (dualOnly f.a) sd (show V.dual.gate y q from b)
    (dualIdle.mpr (f.outerA e).2) (dualIdle.mpr vx) (dualIdle.mpr uy)
    (mt dualIdle.mp (Tight.leftB m.rev f.rev e)) (mt dualIdle.mp (Tight.partnerB m.rev f.rev e b))
    (fun t => (dualIdle.mp t).1 ⟨_,g⟩)
  simpa only [dualBusy,Finset.union_comm] using back

end Q1Grover.Borrowed.One
