import Q1Grover.DirectSum.Distribution
import Q1Grover.DirectSum.Universal

/-! Exact four-layer resource allocation for the direct sum of two
components. The inputs may have no independent identity coordinates;
all such positions are placed in the shared identity register. -/
namespace Q1Grover.Borrowed.DirectSum
open Ambient Combine Layer Classical
noncomputable section
variable {I J : Type} {F : State I → State I} {G : State J → State J}
  {b g : Nat}

abbrev Wire (I J : Type) (b : Nat) := (I ⊕ J) ⊕ Fin b

def left (I J : Type) (b : Nat) (i : I) : Wire I J b := .inl (.inl i)
def right (I J : Type) (b : Nat) (j : J) : Wire I J b := .inl (.inr j)
def joint (F : State I → State I) (G : State J → State J)
    (s : State (Wire I J b)) :=
  Sum.elim (tensor F G (s ∘ Sum.inl)) (s ∘ Sum.inr)

variable {L U V R : Layer (Wire I J b)}

local notation "A" => Set.range (left I J b)
local notation "B" => Set.range (right I J b)

private theorem apart (i : I) (j : J) : left I J b i ≠ right I J b j := by
  intro eq; cases eq

private theorem data_disjoint (w : Wire I J b) (a : A w) (d : B w) : False := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,h⟩ := d
  exact apart i j h.symm

private theorem not_cores (cf : Core F) (cg : Core G)
    (eq : run L U V R = joint F G) (w : Wire I J b)
    (h : Fixed (run L U V R) w) : ∃ i, Sum.inr i = w := by
  cases w with
  | inr i => exact ⟨i,rfl⟩
  | inl i =>
    rw [eq] at h
    exact ((cf.tensor cg).not_fixed (H := joint (b := b) F G)
      Sum.inl_injective (fun _ => rfl) i h).elim

theorem joint_disjoint (cf : Core F) (cg : Core G)
    (eq : run L U V R = joint F G) (red : Reduced U V) :
    ∀ w, enlarge A L U V R w → enlarge B L U V R w → False := by
  apply enlarge_disjoint data_disjoint _ _ red
  · rintro _ ⟨i,rfl⟩ h
    obtain ⟨j,bad⟩ := not_cores cf cg eq _ h
    cases bad
  rintro _ ⟨j,rfl⟩ h
  obtain ⟨i,bad⟩ := not_cores cf cg eq _ h
  cases bad

variable [Fintype I] [Fintype J]

theorem joint_width (cf : Core F) (cg : Core G)
    (eq : run L U V R = joint F G) (red : Reduced U V) :
    (pool A L U V R).card + (pool B L U V R).card ≤ b := by
  have dis : Disjoint (pool A L U V R) (pool B L U V R) :=
    Finset.disjoint_left.mpr fun _ h t => exclusive red data_disjoint
      (mem_pool.mp h) (mem_pool.mp t)
  let f : Fin b → Wire I J b := Sum.inr
  have sub : pool A L U V R ∪ pool B L U V R ⊆ Finset.univ.image f := by
    intro w m
    have fix : Fixed (run L U V R) w := by
      rcases Finset.mem_union.mp m with h|h <;> exact (mem_pool.mp h).1
    obtain ⟨i,t⟩ := not_cores cf cg eq w fix
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,t⟩
  rw [← Finset.card_union_of_disjoint dis]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

/-- `waste` includes every gate touching an unallocated identity wire,
as well as all gates between the two assigned blocks. -/
theorem joint_cost (cf : Core F) (cg : Core G)
    (eq : run L U V R = joint F G) (red : Reduced U V) :
    ∃ m n, FourCost F (pool A L U V R).card m ∧ FourCost G (pool B L U V R).card n ∧
      2*(m+n) + waste (enlarge A L U V R) (enlarge B L U V R) L U V R ≤ 2*total L U V R := by
  have f (s) : run L U V R s ∘ left I J b = F (s ∘ left I J b) := by rw [eq]; rfl
  have q (s) : run L U V R s ∘ right I J b = G (s ∘ right I J b) := by rw [eq]; rfl
  have rest : ∀ s w, w ∉ A → w ∉ B → run L U V R s w = s w := by
    rintro s ((i|j)|k) na nb
    · exact (na ⟨i,rfl⟩).elim
    · exact (nb ⟨j,rfl⟩).elim
    rw [eq]; rfl
  exact distribute (Sum.inl_injective.comp Sum.inl_injective)
    (Sum.inl_injective.comp Sum.inr_injective) f q (Split.of_pair apart f q rest)
    (Split.of_pair (fun i j => (apart j i).symm) q f (fun s w nb na => rest s w na nb))
    red (joint_disjoint cf cg eq red)

theorem trim_price {W : Type} [Fintype W] (L U V R : Layer W) :
    total L (U.diff V) (V.diff U) R ≤ total L U V R ∧
      (total L U V R ≤ total L (U.diff V) (V.diff U) R → Reduced U V) := by
  have x : (U.filter V.gate).cost + (U.diff V).cost = U.cost := divide U V.gate
  have y : (V.filter U.gate).cost + (V.diff U).cost = V.cost := divide V U.gate
  unfold total
  refine ⟨by omega,fun h i j u v => ?_⟩
  have pos : 0 < (U.filter V.gate).cost :=
    Finset.card_pos.mpr ⟨(i,j),mem_edges.mpr ⟨u,v⟩⟩
  omega

private theorem allow {x y m n : Nat} (f : FourCost F x m) (q : FourCost G y n)
    (width : x+y ≤ b) (price : m+n ≤ g) : FourCost (tensor F G) b g := by
  obtain ⟨l,u,v,r,a,c⟩ := (f.tensor q).mono width
  exact ⟨l,u,v,r,a,c.trans price⟩

/-- Two independent components have precisely the joint budgets obtained
by distributing the shared identity positions and the gate cap. -/
theorem budget_iff (cf : Core F) (cg : Core G) :
    FourCost (tensor F G) b g ↔
      ∃ x y m n, x+y ≤ b ∧ m+n ≤ g ∧ FourCost F x m ∧ FourCost G y n := by
  constructor
  · rintro ⟨l,u,v,r,act,cost⟩
    have eq : run l (u.diff v) (v.diff u) r = joint F G :=
      (trim _ _ _ _).trans (funext act)
    obtain ⟨m,n,f,q,le⟩ := joint_cost cf cg eq (diff_reduced u v)
    have upper : total l (u.diff v) (v.diff u) r ≤ g :=
      (trim_price l u v r).1.trans cost
    exact ⟨_,_,m,n,joint_width cf cg eq (diff_reduced u v),by omega,f,q⟩
  rintro ⟨_,_,_,_,le,price,f,q⟩
  exact allow f q le price

theorem width_iff (cf : Core F) (cg : Core G) :
    Four (tensor F G) b ↔ ∃ x y, x+y ≤ b ∧ Four F x ∧ Four G y := by
  constructor
  · rintro ⟨l,u,v,r,act⟩
    have h : FourCost (tensor F G) b (total l u v r) := ⟨l,u,v,r,act,le_rfl⟩
    obtain ⟨x,y,_,_,le,_,f,q⟩ := (budget_iff cf cg).mp h
    exact ⟨x,y,le,f.four,q.four⟩
  rintro ⟨x,y,le,⟨l,u,v,r,a⟩,⟨p,q,s,t,d⟩⟩
  have f : FourCost F x (total l u v r) := ⟨l,u,v,r,a,le_rfl⟩
  have z : FourCost G y (total p q s t) := ⟨p,q,s,t,d,le_rfl⟩
  exact ((f.tensor z).mono le).four

theorem zero_iff (cf : Core F) (cg : Core G) :
    FourCost (tensor F G) 0 g ↔
      ∃ m n, m+n ≤ g ∧ FourCost F 0 m ∧ FourCost G 0 n := by
  rw [budget_iff cf cg]
  constructor
  · rintro ⟨x,y,m,n,le,h,f,q⟩
    rw [show x = 0 by omega] at f
    rw [show y = 0 by omega] at q
    exact ⟨m,n,h,f,q⟩
  rintro ⟨m,n,h,f,q⟩
  exact ⟨0,0,m,n,le_rfl,h,f,q⟩

/-- Stronger than existence of a decomposed optimum: every optimum
already consists of two disjoint circuits plus idle identity positions. -/
theorem optimal (cf : Core F) (cg : Core G)
    (eq : run L U V R = joint F G)
    (low : ∀ g, FourCost (tensor F G) b g → total L U V R ≤ g) :
    let C := enlarge A L U V R
    let D := enlarge B L U V R
    Reduced U V ∧ (∀ w, C w → D w → False) ∧
      Covered C D L ∧ Covered C D U ∧ Covered C D V ∧ Covered C D R := by
  have red : Reduced U V := (trim_price L U V R).2 (low _
    ⟨L,U.diff V,V.diff U,R,fun s => congrFun ((trim _ _ _ _).trans eq) s,le_rfl⟩)
  obtain ⟨m,n,f,q,le⟩ := joint_cost cf cg eq red
  have bound := low _ (allow f q (joint_width cf cg eq red) le_rfl)
  have dis := joint_disjoint cf cg eq red
  exact ⟨red,dis,no_waste dis (by omega)⟩

end
end Q1Grover.Borrowed.DirectSum
