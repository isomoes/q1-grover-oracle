import Q1Grover.BorrowedTwoModel
import Q1Grover.BorrowedTwoFork

/-! Partner sets in a minimum-width form at a fixed gate cap. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Classical Width.Six
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B M : Layer W}
  {x y p t : W} {S : Finset W}

def neighbours (M : Layer W) (S : Finset W) :=
  Finset.univ.filter fun p => ∃ x ∈ S, Link M x p

def partners (U A B : Layer W) := neighbours U (ports A B)
def mandatory (U A B : Layer W) := ports B A ∪ partners U A B
def exits (L U A B : Layer W) := neighbours L (mandatory U A B) \ mandatory U A B

theorem mem_neighbours : p ∈ neighbours M S ↔ ∃ x ∈ S, Link M x p := by
  simp [neighbours]

omit [Fintype W] in
theorem linked (h : ¬M.Idle x) : ∃ y, Link M x y := by
  by_cases q : M.Source x
  · obtain ⟨y,g⟩ := q
    exact ⟨y,.inl g⟩
  obtain ⟨y,g⟩ := Classical.byContradiction (fun z => h ⟨q,z⟩)
  exact ⟨y,.inr g⟩

theorem neighbours_card (h : S ⊆ busy M) : (neighbours M S).card = S.card := by
  choose a t using fun x : S => linked (mem_busy.mp (h x.property))
  have inj : Function.Injective a := fun i j eq => Subtype.ext <|
    (t i).symm.unique (eq.symm ▸ (t j).symm : Link M (a i) j.val)
  have eq : neighbours M S = Finset.univ.image a := by
    ext p
    rw [mem_neighbours,Finset.mem_image]
    constructor
    · rintro ⟨x,hx,l⟩
      exact ⟨⟨x,hx⟩,Finset.mem_univ _,(t ⟨x,hx⟩).unique l⟩
    rintro ⟨x,_,rfl⟩
    exact ⟨_,x.property,t x⟩
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]

theorem even_closed (h : S ⊆ busy M) (all : neighbours M S ⊆ S) :
    ∃ c, S.card = 2*c := by
  let N := M.restrict fun x => x ∈ S
  have eq : S = busy N := by
    ext x
    rw [mem_busy]
    constructor
    · intro hx
      obtain ⟨y,g⟩ := linked (mem_busy.mp (h hx))
      have hy := all (mem_neighbours.mpr ⟨x,hx,g⟩)
      exact (show Link N x y from g.imp (fun a => ⟨a,hx,hy⟩) (fun a => ⟨a,hy,hx⟩)).active
    intro t
    obtain ⟨y,g|g⟩ := linked t
    · exact g.2.1
    exact g.2.2
  exact ⟨N.cost,eq ▸ busy_card N⟩

theorem port_busy (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    ports A B ⊆ busy U := by
  intro i hi
  rw [mem_busy]
  rcases mem_ports.mp hi with ⟨_,a⟩|⟨_,b⟩
  · exact fun z => z.1 (Minimal.occupiedA (Tight.minimal o.tight) f a)
  exact fun z => z.2 (Minimal.occupiedB (Tight.minimal o.tight) f b)

theorem partners_card (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    (partners U A B).card = A.cost+B.cost :=
  (neighbours_card (port_busy o f)).trans (ports_card f)

theorem partner_iff (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    p ∈ partners U A B ↔ (∃ x y, A.gate x y ∧ U.gate x p) ∨
      (∃ x y, B.gate y x ∧ U.gate p x) := by
  rw [partners,mem_neighbours]
  constructor
  · rintro ⟨x,hx,g⟩
    rcases mem_ports.mp hx with ⟨y,a⟩|⟨y,b⟩
    · obtain ⟨q,h⟩ := Minimal.occupiedA (Tight.minimal o.tight) f a
      have eq : q = p := Link.unique (.inl h) g
      exact .inl ⟨x,y,a,eq ▸ h⟩
    obtain ⟨q,h⟩ := Minimal.occupiedB (Tight.minimal o.tight) f b
    have eq : q = p := Link.unique (.inr h) g
    exact .inr ⟨x,y,b,eq ▸ h⟩
  rintro (⟨x,y,a,g⟩|⟨x,y,b,g⟩)
  · exact ⟨x,mem_ports.mpr (.inl ⟨y,a⟩),.inl g⟩
  exact ⟨x,mem_ports.mpr (.inr ⟨y,b⟩),.inr g⟩

theorem partner_active (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (h : p ∈ partners U A B) : ¬L.Idle p ∧ ¬U.Idle p ∧ ¬V.Idle p := by
  rcases (partner_iff o f).mp h with ⟨_,_,a,g⟩ | ⟨_,_,b,g⟩
  · exact ⟨Tight.partnerA o.tight f a g,fun z => z.2 ⟨_,g⟩,Tight.partnerAV o.tight f a g⟩
  exact ⟨Tight.partnerB o.tight f b g,fun z => z.1 ⟨_,g⟩,Tight.partnerBV o.tight f b g⟩

theorem partners_sub (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    partners U A B ⊆ busy U ∩ busy V := by
  intro i hi
  have h := partner_active o f hi
  exact Finset.mem_inter.mpr ⟨mem_busy.mpr h.2.1,mem_busy.mpr h.2.2⟩

omit [Fintype W] in
theorem ports_free (f : Form D L U V R A B) (u : ¬U.Idle p) (v : ¬V.Idle p) :
    A.Idle p ∧ B.Idle p := by
  exact ⟨⟨fun ⟨_,a⟩ => v (f.back.right a).1,fun ⟨_,a⟩ => u (f.front.left a).2⟩,
    ⟨fun ⟨_,b⟩ => u (f.front.right b).1,fun ⟨_,b⟩ => v (f.back.left b).2⟩⟩

theorem mandatory_card (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) : (mandatory U A B).card = 4 := by
  have dis : Disjoint (ports B A) (partners U A B) :=
    Finset.disjoint_left.mpr fun i x p =>
      (partner_active o f p).2.1 (front_idle f.rev i x).2
  rw [mandatory,Finset.card_union_of_disjoint dis,ports_card f.rev,partners_card o f]
  omega

theorem mandatory_busy (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    mandatory U A B ⊆ busy L ∩ busy V := by
  intro i hi
  rw [Finset.mem_inter,mem_busy,mem_busy]
  rcases Finset.mem_union.mp hi with h|h
  · have v := mem_busy.mp (port_busy o.rev f.rev h)
    rcases mem_ports.mp h with ⟨_,b⟩|⟨_,a⟩
    · exact ⟨Tight.leftB o.tight f b,v⟩
    exact ⟨Tight.leftA o.tight f a,v⟩
  have m := partner_active o f h
  exact ⟨m.1,m.2.2⟩

omit [Fintype W] in
theorem dualLink : Link M.dual x y ↔ Link M x y := or_comm

theorem mate_busy (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (h : x ∈ mandatory U A B) (g : Link L x t) : t ∈ busy U ∪ busy V := by
  by_contra miss
  simp only [Finset.mem_union,mem_busy,not_or,not_not] at miss
  have m : Minimal D L U V R A B := Tight.minimal o.tight
  have dual (j p q : W) (b : B.gate q j) (u : U.gate p j)
      (d : Link L q t ∨ Link L p t) : False :=
    fork_mate (o.dual f) (flipForm f) b u
      (d.imp dualLink.mpr dualLink.mpr) (idleDual.mpr miss.1) (idleDual.mpr miss.2)
  rcases Finset.mem_union.mp h with w|w
  · rcases mem_ports.mp w with ⟨j,b⟩|⟨j,a⟩
    · obtain ⟨p,u⟩ := Minimal.occupiedB m f b
      exact dual _ _ _ b u (.inl g)
    obtain ⟨p,u⟩ := Minimal.occupiedA m f a
    exact fork_mate o f a u (.inl g) miss.1 miss.2
  rcases (partner_iff o f).mp w with ⟨_,_,a,u⟩ | ⟨_,_,b,u⟩
  · exact fork_mate o f a u (.inr g) miss.1 miss.2
  exact dual _ _ _ b u (.inr g)

theorem side_set (o : Optimal D L U V R A B) (f : Form D L U V R A B) :
    mandatory U A B ∪ exits L U A B ⊆ busy L ∩ (busy U ∪ busy V) := by
  intro t ht
  rcases Finset.mem_union.mp ht with a|b
  · obtain ⟨l,v⟩ := Finset.mem_inter.mp (mandatory_busy o f a)
    exact Finset.mem_inter.mpr ⟨l,Finset.mem_union_right _ v⟩
  obtain ⟨x,h,g⟩ := mem_neighbours.mp (Finset.mem_sdiff.mp b).1
  exact Finset.mem_inter.mpr ⟨mem_busy.mpr g.symm.active,mate_busy o f h g⟩

theorem side_card (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) :
    4 + (exits L U A B).card ≤ (busy L ∩ (busy U ∪ busy V)).card := by
  have dis : Disjoint (mandatory U A B) (exits L U A B) :=
    Finset.disjoint_left.mpr fun _ x y => (Finset.mem_sdiff.mp y).2 x
  have h := Finset.card_le_card (side_set o f)
  rwa [Finset.card_union_of_disjoint dis,mandatory_card o f two] at h

theorem exits_even (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost + B.cost = 2) : ∃ c, (exits L U A B).card = 2*c := by
  let S := mandatory U A B ∪ exits L U A B
  have h : S ⊆ busy L := (side_set o f).trans Finset.inter_subset_left
  have all : neighbours L S ⊆ S := by
    intro t ht
    obtain ⟨x,hx,g⟩ := mem_neighbours.mp ht
    rcases Finset.mem_union.mp hx with s|s
    · by_cases z : t ∈ mandatory U A B
      · exact Finset.mem_union_left _ z
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨mem_neighbours.mpr ⟨x,s,g⟩,z⟩)
    obtain ⟨q,u,a⟩ := mem_neighbours.mp (Finset.mem_sdiff.mp s).1
    exact Finset.mem_union_left _ ((a.symm.unique g) ▸ u)
  obtain ⟨c,eq⟩ := even_closed h all
  have dis : Disjoint (mandatory U A B) (exits L U A B) :=
    Finset.disjoint_left.mpr fun _ x y => (Finset.mem_sdiff.mp y).2 x
  rw [show S = _ from rfl,Finset.card_union_of_disjoint dis,mandatory_card o f two] at eq
  exact ⟨c-2,by omega⟩

end
end Q1Grover.Borrowed.Two
