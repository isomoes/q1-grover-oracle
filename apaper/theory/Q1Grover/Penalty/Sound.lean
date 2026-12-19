import Q1Grover.Penalty.Check
import Q1Grover.Penalty.Block
namespace Q1Grover.Borrowed.Sharp.Penalty
open Probe Minimum Port
open Cut (push Mask push_keep)
open BorrowedExample (dataWires)
open private join_at extend_ok from Q1Grover.Minimum.Join
open private injective_paths accepts_any from Q1Grover.Minimum.Projection

variable {W : Type} {e : Fin 5 → W} {L U E V R : Layer W}
  {a b c d : Mask W} {l p r q : Profile 5}

open Classical in
noncomputable def touches (e : Fin 5 → W) (A : Layer W) :=
  fee (fun i => decide (¬A.Idle (e i)))

noncomputable def localCharge (e : Fin 5 → W) (t : List (Layer W)) :=
  (t.map (touches e)).sum

private theorem fee_le {u : Fin 5 → Bool}
    (used : ∀ i, u i = true → ¬L.Idle (e i)) : fee u ≤ touches e L := by
  classical
  unfold touches fee
  generalize (sites : List (Fin 5)) = xs
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    by_cases h : u i = true
    · simpa [h,used i h] using ih
    by_cases a : L.Idle (e i) <;> simp [h,a] at ih ⊢ <;> omega

private theorem touches_le [Fintype W] (inj : Function.Injective e) {u : Fin 5 → Bool}
    (used : ∀ i, u i = true → ¬L.Idle (e i)) :
    fee u ≤ endpoints (dataWires e) L := by
  classical
  let s := (sites.filter u).toFinset
  let f := L.edges.filter fun g => dataWires e g.1
  let g := L.edges.filter fun g => dataWires e g.2
  have sub : s.image e ⊆ f.image Prod.fst ∪ g.image Prod.snd := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have h := used i (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    by_cases ctrl : L.Source (e i)
    · obtain ⟨v,t⟩ := ctrl
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(e i,v),Finset.mem_filter.mpr ⟨Layer.mem_edges.mpr t,i,rfl⟩,rfl⟩)
    obtain ⟨v,t⟩ := not_not.mp (fun bad => h ⟨ctrl,bad⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(v,e i),Finset.mem_filter.mpr ⟨Layer.mem_edges.mpr t,i,rfl⟩,rfl⟩)
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  rw [Finset.card_image_of_injOn (fun _ _ _ _ h => inj h)] at le
  have nd : (sites.filter u).Nodup := (List.nodup_finRange 5).filter _
  exact (List.toFinset_card_of_nodup nd).symm.le.trans le

theorem localCharge_le [Fintype W] (inj : Function.Injective e) (t : List (Layer W)) :
    localCharge e t ≤ charge (dataWires e) t := by
  classical
  induction t with
  | nil => exact le_rfl
  | cons A t ih =>
    exact Nat.add_le_add (touches_le inj (fun _ h => of_decide_eq_true h)) ih

private theorem paid (inj : Function.Injective e) (L U : Layer W)
    (ha : ZeroOutside e a) (hb : ZeroOutside e b) :
    ∃ l p, Half e L (after (view e a b) l) l p
      (push U (push L a)) (push U.dual (push L.dual b)) ∧
      sideFee (after (view e a b) l) l p ≤
        touches e L + touches e U := by
  obtain ⟨l,d⟩ := describe inj L
  let x := view e (push L a) (push L.dual b)
  let z := view e (push U (push L a)) (push U.dual (push L.dual b))
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice fun j => path_port (path_two L U ha hb j)
  have cut : after x p = z := funext fun j => (hp j).1.symm
  have paths (j k) (f : forced x p j k = true) : Minimum.Via e L U k j := by
    apply forced_path _ f
    rw [cut]
    exact (hp j).2
  refine ⟨l,p,?_⟩
  rw [d.rows ha hb]
  constructor
  · refine ⟨d,fun j k => ?_,injective_paths inj paths,cut,?_,?_⟩
    · exact or_iff_not_imp_left.mpr fun used =>
        Bool.eq_false_iff.mpr fun f => used ((paths j k f).free_at d)
    · apply accepts_any ha _ paths Prod.fst (fun _ => rfl) (by intro i; rw [cut]; rfl)
      intro i w out g
      cases h : l i with
      | free => rfl
      | src k => exact (out ⟨k,L.out_eq ((d.src i k).mp h) g⟩).elim
      | dst k => exact (L.separate ((d.dst i k).mp h) g).elim
    apply accepts_any (L := L.dual) (U := U.dual) hb _ (fun j k f => (paths j k f).dual)
      Prod.snd (fun _ => rfl) (by intro i; rw [cut]; rfl)
    intro i w out g
    cases h : l i with
    | free => rfl
    | src k => exact (L.separate g ((d.src i k).mp h)).elim
    | dst k => exact (out ⟨k,L.in_eq ((d.dst i k).mp h) g⟩).elim
  apply Nat.add_le_add (fee_le _) (fee_le _)
  · intro i hi idle
    have f : l i = free := by
      cases h : l i with
      | free => rfl
      | src j => exact (idle.1 ⟨_,(d.src i j).mp h⟩).elim
      | dst j => exact (idle.2 ⟨_,(d.dst i j).mp h⟩).elim
    have sp : spare x l p i = true := by
      rw [spare,Bool.and_eq_true]
      refine ⟨beq_iff_eq.mpr f,List.all_eq_true.mpr fun j _ => ?_⟩
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro t
      rcases paths j i t with ⟨w,_,g,_⟩|⟨w,_,_,g⟩
      · exact idle.1 ⟨_,g⟩
      exact idle.2 ⟨_,g⟩
    change (!spare x l p i) = true at hi
    simp [sp] at hi
  intro i hi idle
  have use := (hp i).2
  cases h : p i with
  | free => simp [h] at hi
  | src j =>
    rw [h] at use
    rcases use with ⟨w,_,g,_⟩|⟨g,_⟩ <;> exact idle.1 ⟨_,g⟩
  | dst j =>
    rw [h] at use
    rcases use with ⟨w,_,_,g⟩|⟨g,_⟩ <;> exact idle.2 ⟨_,g⟩

theorem sound (checked : outer.all checkRow = true) (inj : Function.Injective e)
    (ha : ZeroOutside e a) (ea : view e a a = start)
    (hc : ZeroOutside e c) (hd : ZeroOutside e d) (ec : view e c d = finalBoard)
    (m : push E (push U (push L a)) = push V (push R c))
    (t : push E.dual (push U.dual (push L.dual a)) = push V.dual (push R.dual d)) :
    18 ≤ localCharge e [L,U,E,V,R] := by
  obtain ⟨l,p,left,lp⟩ := paid inj L U ha ha
  obtain ⟨r,q,right,rq⟩ := paid inj R V hc hd
  rw [ea] at left lp
  rw [ec] at right rq
  let x := after start l
  let y := after finalBoard r
  have each (i : Fin 5) := join_at left right m t i
  have ds (i : Fin 5) : (p i,q i) ∈ options x y i := List.mem_flatMap.mpr
    ⟨_,mem_ports _,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem_ports _,(each i).1⟩,rfl⟩⟩
  have ok : supportedBoth x y l r p q = true := by
    rw [supportedBoth,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨left.unique,right.unique⟩,List.all_eq_true.mpr fun i _ => (each i).2⟩
  have testLR : test l r = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked _ (grow_complete left.desc
      (initial_fits left.desc))) _ (grow_complete right.desc (initial_fits right.desc))
  rw [test,Bool.or_eq_true] at testLR
  rcases testLR with empty|all
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp empty
    have mem := ds i
    change (options x y i).isEmpty = true at hi
    simp [List.isEmpty_iff.mp hi] at mem
  have cost := List.all_eq_true.mp all _ (extend_ok left.valid right.valid ds)
  change (expensive x y l r p q || !supportedBoth x y l r p q) = true at cost
  simp only [ok,Bool.not_true,Bool.or_false,expensive,decide_eq_true_eq] at cost
  have mid : middleFee (after x p) (after y q) ≤ touches e E := by
    unfold x y
    rw [left.cut,right.cut,← m,← t]
    apply fee_le
    intro i hi idle
    simp [view,push_keep idle.2,push_keep (show ¬E.dual.Target (e i) from idle.1)] at hi
  apply cost.trans
  have le := Nat.add_le_add (Nat.add_le_add lp rq) mid
  refine le.trans ?_
  simp only [localCharge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

end Q1Grover.Borrowed.Sharp.Penalty
