import Q1Grover.BorrowedResidueMoves
import Q1Grover.BorrowedResidueIdle
import Q1Grover.BorrowedThreshold

/-! One extra data wire prevents saturation. In a form minimizing the
number of relays, the partners used by U must also be occupied in L and V.
With 3k+1 wires all three layers have exactly k gates by parity. This leaves
the same spare wire in each layer, even after reversing time. -/

namespace Q1Grover.Borrowed.Width
open Layer Classical
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B M : Layer W} {t : W}

def busy (M : Layer W) := Finset.univ.filter fun i => ¬M.Idle i
def ports (A B : Layer W) :=
  (Finset.univ.filter A.Source) ∪ (Finset.univ.filter B.Target)

theorem mem_busy : t ∈ busy M ↔ ¬M.Idle t := by simp [busy]
theorem mem_ports : t ∈ ports A B ↔ A.Source t ∨ B.Target t := by simp [ports]

theorem busy_card (M : Layer W) : (busy M).card = 2 * M.cost := by
  have eq : busy M = ports M M := by
    ext i
    rw [mem_busy,mem_ports,Idle]
    tauto
  have dis : Disjoint (Finset.univ.filter M.Source) (Finset.univ.filter M.Target) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨_,g⟩ := (Finset.mem_filter.mp hi).2
    exact not_target g (Finset.mem_filter.mp ht).2
  rw [eq,ports,Finset.card_union_of_disjoint dis,source_card,target_card]
  omega

theorem ports_card (f : Form D L U V R A B) :
    (ports A B).card = A.cost + B.cost := by
  have dis : Disjoint (Finset.univ.filter A.Source) (Finset.univ.filter B.Target) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨_,a⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨_,b⟩ := (Finset.mem_filter.mp ht).2
    exact f.ba b a
  rw [ports,Finset.card_union_of_disjoint dis,source_card,target_card]

private theorem room (f : Form D L U V R A B) (only : Only D M)
    (idle : ∀ i ∈ ports A B, M.Idle i)
    (n : dataCount D ≤ 3 * (A.cost + B.cost) + 1) :
    (busy M).card ≤ 2 * (A.cost + B.cost) := by
  have sub : busy M ∪ ports A B ⊆ Finset.univ.filter D := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with h|h
    · by_contra no
      exact mem_busy.mp h ⟨fun ⟨_,g⟩ => no (only g).1,fun ⟨_,g⟩ => no (only g).2⟩
    rcases mem_ports.mp h with ⟨_,a⟩|⟨_,b⟩
    · exact (f.a a).1
    exact (f.b b).2
  have dis : Disjoint (busy M) (ports A B) :=
    Finset.disjoint_left.mpr fun i hi h => mem_busy.mp hi (idle i h)
  have bound := (Finset.card_le_card sub).trans n
  rw [Finset.card_union_of_disjoint dis,ports_card f,busy_card] at bound
  rw [busy_card]
  omega

theorem front_idle (f : Form D L U V R A B) (i : W) (hi : i ∈ ports A B) :
    L.Idle i ∧ V.Idle i := by
  rcases mem_ports.mp hi with ⟨_,a⟩|⟨_,b⟩
  · exact ⟨(f.outerA a).1,(f.back.right a).1⟩
  exact ⟨(f.outerB b).2,(f.back.left b).2⟩

namespace Best
variable (m : Best D L U V R A B) (f : Form D L U V R A B)
include m f

private theorem partners :
    A.cost + B.cost ≤ (busy U ∩ busy L ∩ busy V).card := by
  let S := ports A B
  let P := busy U ∩ busy L ∩ busy V
  have ex (i : S) : ∃ p : P, U.gate i.val p.val ∨ U.gate p.val i.val := by
    rcases mem_ports.mp i.property with ⟨_,a⟩|⟨_,b⟩
    · obtain ⟨p,u⟩ := Minimal.occupiedA m.minimal f a
      obtain ⟨l,v⟩ := m.partnerA f a u
      exact ⟨⟨p,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨mem_busy.mpr fun h => h.2 ⟨_,u⟩,mem_busy.mpr l⟩,mem_busy.mpr v⟩⟩,.inl u⟩
    obtain ⟨p,u⟩ := Minimal.occupiedB m.minimal f b
    obtain ⟨l,v⟩ := m.partnerB f b u
    exact ⟨⟨p,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨mem_busy.mpr fun h => h.1 ⟨_,u⟩,mem_busy.mpr l⟩,mem_busy.mpr v⟩⟩,.inr u⟩
  obtain ⟨p,h⟩ := axiomOfChoice ex
  rw [← ports_card f]
  apply Finset.card_le_card_of_injective (f := p)
  intro i j eq
  have u := h i
  rw [eq] at u
  apply Subtype.ext
  rcases u with a|a <;> rcases h j with b|b
  · exact U.in_eq a b
  · exact (U.separate a b).elim
  · exact (U.separate b a).elim
  · exact U.out_eq a b

private theorem spare_left (n : dataCount D ≤ 3 * (A.cost + B.cost) + 1)
    (hu : U.Idle t) (hy : t ∉ ports B A) : L.Idle t ∧ V.Idle t := by
  let P := busy U ∩ busy L ∩ busy V
  have dis : Disjoint (ports B A) P := by
    apply Finset.disjoint_left.mpr
    intro i y p
    exact mem_busy.mp (Finset.mem_inter.mp (Finset.mem_inter.mp p).1).1 (front_idle f.rev i y).2
  have le : 2 * (A.cost + B.cost) ≤ (ports B A ∪ P).card := by
    rw [Finset.card_union_of_disjoint dis,ports_card f.rev]
    have z : A.cost + B.cost ≤ P.card := m.partners f
    omega
  have sub : ports B A ∪ P ⊆ busy L ∩ busy V := by
    intro i hi
    rcases Finset.mem_union.mp hi with y|p
    · apply Finset.mem_inter.mpr
      rw [mem_busy,mem_busy]
      rcases mem_ports.mp y with ⟨_,b⟩|⟨_,a⟩
      · exact ⟨m.leftB f b,fun h => h.1 (Minimal.occupiedA (minimal m.rev) f.rev b)⟩
      exact ⟨m.leftA f a,fun h => h.2 (Minimal.occupiedB (minimal m.rev) f.rev a)⟩
    obtain ⟨a,b⟩ := Finset.mem_inter.mp p
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp a).2,b⟩
  have miss : t ∉ ports B A ∪ P := by
    intro h
    have p := (Finset.mem_union.mp h).resolve_left hy
    exact mem_busy.mp (Finset.mem_inter.mp (Finset.mem_inter.mp p).1).1 hu
  have free (M : Layer W) (only : Only D M) (idle : ∀ i ∈ ports A B, M.Idle i)
      (s : ports B A ∪ P ⊆ busy M) : M.Idle t := by
    have eq := Finset.eq_of_subset_of_card_le s ((room f only idle n).trans le)
    by_contra h
    exact miss (eq.symm ▸ mem_busy.mpr h)
  exact ⟨free L f.l (fun i h => (front_idle f i h).1)
      (fun _ h => (Finset.mem_inter.mp (sub h)).1),
    free V f.v (fun i h => (front_idle f i h).2)
      (fun _ h => (Finset.mem_inter.mp (sub h)).2)⟩

/-- The parity obstruction is a spare data wire, not merely a spare
endpoint in each of several unrelated layers. -/
theorem spare (n : dataCount D = 3 * (A.cost + B.cost) + 1) :
    ∃ t, D t ∧ L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t ∧ A.Idle t ∧ B.Idle t := by
  have bound := room f.rev f.u (fun i h => (front_idle f.rev i h).2) (by omega)
  have lt : (busy U ∪ ports B A).card < (Finset.univ.filter D).card := by
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    rw [ports_card f.rev]
    change _ < dataCount D
    omega
  obtain ⟨i,d,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have hu : U.Idle i := by
    by_contra h
    exact miss (Finset.mem_union.mpr (.inl (mem_busy.mpr h)))
  have hy : i ∉ ports B A := fun h => miss (Finset.mem_union.mpr (.inr h))
  have hx : i ∉ ports A B := by
    intro h
    rcases mem_ports.mp h with ⟨_,a⟩|⟨_,b⟩
    · exact hu.1 (Minimal.occupiedA m.minimal f a)
    exact hu.2 (Minimal.occupiedB m.minimal f b)
  obtain ⟨hl,hv⟩ := m.spare_left f n.le hu hy
  have hr := (spare_left m.rev f.rev (by omega) hv hx).1
  exact ⟨i,(Finset.mem_filter.mp d).2,hl,hu,hv,hr,
    ⟨fun a => hx (mem_ports.mpr (.inl a)),fun a => hy (mem_ports.mpr (.inr a))⟩,
    ⟨fun b => hy (mem_ports.mpr (.inl b)),fun b => hx (mem_ports.mpr (.inr b))⟩⟩

end Best

theorem best_form (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z T P Q, Form D X Y Z T P Q ∧ Best D X Y Z T P Q ∧
      full X Y Z T P Q = run L U V R ∧ P.cost + Q.cost ≤ borrowedCount D ∧
      kStar D L U V R ≤ P.cost + Q.cost := by
  obtain ⟨A,B,e,eq,_⟩ := Expansion.reexpand_cost f g
  let ok := fun k => ∃ X Y Z T P Q, Form D X Y Z T P Q ∧
    full X Y Z T P Q = run L U V R ∧ P.cost + Q.cost = k
  have initial : ok (A.cost+B.cost) :=
    ⟨_,_,_,_,_,_,ofExpansion e,(funext e.correct).symm.trans eq,rfl⟩
  have ex : ∃ k, ok k := ⟨_,initial⟩
  obtain ⟨X,Y,Z,T,P,Q,h,act,w⟩ := Nat.find_spec ex
  have cap := w.trans_le ((Nat.find_min' ex initial).trans e.capacity)
  refine ⟨X,Y,Z,T,P,Q,h,?_,act,cap,?_⟩
  · intro _ _ _ _ _ _ a b
    exact w.trans_le (Nat.find_min' ex ⟨_,_,_,_,_,_,a,b.symm.trans act,rfl⟩)
  let p := h.allocate cap
  exact (kStar_le D ((funext p.correct).trans act)).trans_eq p.width

/-- With 3r+1 data wires, r>0, no action needs r borrowed wires for depth four. -/
theorem residue_bound (f : Restores D (run L U V R)) (g : Independent D (run L U V R))
    {r : Nat} (n : dataCount D = 3*r + 1) (pos : 0 < r) : kStar D L U V R < r := by
  obtain ⟨X,Y,Z,T,P,Q,h,m,act,cap,le⟩ := best_form f g
  have := Minimal.bound m.minimal h
  by_cases eq : P.cost + Q.cost = r
  · obtain ⟨t,d,idle⟩ := m.spare h (by omega)
    obtain ⟨_,_,_,_,e,w⟩ := idle_reduce h d idle (by omega) cap
    exact ((kStar_le D ((funext e).trans act)).trans_lt w).trans_eq eq
  omega

end
end Q1Grover.Borrowed.Width
