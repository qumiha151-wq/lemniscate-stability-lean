import SolitonClassification.ArcConclusion

/-! # Countable families and disjoint unions -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

/-- A countable gluing operation. At the last stage the labels are unique. -/
def Assembly {X : Type} (unique : Prop) (P : Set X → Prop) (s : Set X) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (a : ι → Set X), (∀ i, P (a i)) ∧
    (∀ x, x ∈ s ↔ ∃ i, x ∈ a i) ∧
    (unique → ∀ (x : X) (i j : ι), x ∈ a i → x ∈ a j → i=j)

abbrev Cover {X : Type} := @Assembly X False
abbrev Split {X : Type} := @Assembly X True

namespace Assembly

variable {X : Type} {s : Set X} {P Q : Set X → Prop} {u : Prop}

theorem one (p : P s) : Assembly u P s := by
  exact ⟨Unit,inferInstance,fun _ => s,fun _ => p,by simp,fun _ _ _ _ _ _ => rfl⟩

theorem empty : Assembly u P (∅ : Set X) := by
  exact ⟨Empty,inferInstance,fun _ => ∅,fun i => i.elim,by simp,fun _ _ i => i.elim⟩

theorem forget (h : Assembly u P s) : Cover P s := by
  obtain ⟨ι,c,a,i,j,_⟩ := h
  exact ⟨ι,c,a,i,j,False.elim⟩

theorem mono (h : Assembly u P s) (m : ∀ t ⊆ s, P t → Q t) : Assembly u Q s := by
  obtain ⟨ι,c,a,i,j,k⟩ := h
  exact ⟨ι,c,a,fun r => m _ (fun x hx => (j x).mpr ⟨r,hx⟩) (i r),j,k⟩

theorem bind (h : Assembly u P s) (m : ∀ t ⊆ s, P t → Assembly u Q t) :
    Assembly u Q s := by
  obtain ⟨ι,c,a,i,j,k⟩ := h
  have w (r : ι) := m _ (fun x hx => (j x).mpr ⟨r,hx⟩) (i r)
  choose κ g b B J K using w
  let : Countable ι := c
  let : ∀ r, Countable (κ r) := g
  refine ⟨Sigma κ,inferInstance,fun t => b t.1 t.2,fun t => B t.1 t.2,?_,?_⟩
  · intro x;rw [j]
    exact ⟨fun ⟨r,hr⟩ => ((J r x).mp hr).elim (fun l hl => ⟨⟨r,l⟩,hl⟩),
      fun ⟨⟨r,l⟩,hl⟩ => ⟨r,(J r x).mpr ⟨l,hl⟩⟩⟩
  · rintro hu x ⟨r,l⟩ ⟨r',l'⟩ hl hl'
    have e := k hu x r r' ((J r x).mpr ⟨l,hl⟩) ((J r' x).mpr ⟨l',hl'⟩)
    subst r'
    exact congrArg (Sigma.mk r) (K r hu x l l' hl hl')

end Assembly

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

namespace Assembly

variable {X Y : Type} {s t : Set X} {P Q : Set X → Prop} {u : Prop}

theorem indexed {ι : Type} [Countable ι] (a : ι → Set X) (h : ∀ i, Assembly u P (a i))
    (m : ∀ x,x∈s ↔ ∃ i,x∈a i)
    (d : u → ∀ x i j,x∈a i → x∈a j → i=j) : Assembly u P s :=
  (show Assembly u (Assembly u P) s from ⟨ι,inferInstance,a,h,m,d⟩).bind (fun _ _ z => z)

theorem on_or (p : Assembly u P s) (q : Assembly u P t) (m : u → Disjoint s t) :
    Assembly u P (s ∪ t) := by
  apply indexed (fun b : Bool => if b then s else t)
  · intro b;cases b
    · exact q
    · exact p
  · intro x;simp [or_comm]
  · intro hu x i j a b
    have r : x∈s → x∈t → False := fun l h => Set.disjoint_left.mp (m hu) l h
    cases i <;> cases j
    · rfl
    · exact (r b a).elim
    · exact (r a b).elim
    · rfl

theorem image (p : Assembly u P s) {f : X → Y} {R : Set Y → Prop}
    (i : InjOn f s) (h : ∀ t ⊆ s,P t → R (f '' t)) : Assembly u R (f '' s) := by
  obtain ⟨ι,c,a,b,d,e⟩ := p
  have sub (j : ι) : a j ⊆ s := fun x hx => (d x).mpr ⟨j,hx⟩
  refine ⟨ι,c,fun j => f '' a j,fun j => h _ (sub j) (b j),?_,?_⟩
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := (d x).mp hx
      exact ⟨j,x,hj,rfl⟩
    · rintro ⟨j,x,hx,rfl⟩;exact ⟨x,sub j hx,rfl⟩
  · rintro hu _ j l ⟨x,hx,rfl⟩ ⟨y,hy,r⟩
    exact e hu x j l hx (i (sub l hy) (sub j hx) r ▸ hy)

end Assembly

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

namespace Assembly

variable {X : Type} {s t : Set X} {P Q R : Set X → Prop} {u : Prop}

theorem cross (p : Assembly u P s) (q : Assembly u Q t)
    (m : ∀ a b,P a → Q b → R (a ∩ b)) : Assembly u R (s ∩ t) := by
  obtain ⟨ι,c,a,h,g,k⟩ := p
  obtain ⟨κ,d,b,i,r,z⟩ := q
  let _ := c;let _ := d
  refine ⟨ι × κ,inferInstance,fun e => a e.1 ∩ b e.2,
      fun e => m _ _ (h e.1) (i e.2),?_,?_⟩
  · intro x;rw [mem_inter_iff,g,r]
    exact ⟨fun ⟨⟨j,a1⟩,⟨l,b1⟩⟩ => ⟨⟨j,l⟩,a1,b1⟩,fun ⟨e,a1,b1⟩ => ⟨⟨e.1,a1⟩,e.2,b1⟩⟩
  · exact fun hu x j l a1 b1 => Prod.ext (k hu x _ _ a1.1 b1.1) (z hu x _ _ a1.2 b1.2)

theorem inter (m : ∀ a b,P a → P b → P (a ∩ b)) (p : Assembly u P s) (q : Assembly u P t) :
    Assembly u P (s ∩ t) := p.cross q m

theorem flatten (p : Assembly u (Assembly u P) s) : Assembly u P s := p.bind (fun _ _ z => z)

end Assembly

theorem cover_union {X ι : Type} [Countable ι] {s : Set X} {P : Set X → Prop}
    {a : ι → Set X} (h : ∀ i,Cover P (a i)) (m : ∀ x,x ∈ s ↔ ∃ i,x ∈ a i) :
    Cover P s := Assembly.indexed a h m False.elim

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

/-- Remove overlaps by assigning each point to its first label.
Only finitely many exclusions are made at each stage. -/
theorem disjointize {X ι : Type} [Countable ι] {s : Set X} {P : Set X → Prop}
    {a : ι → Set X} (m : ∀ x,x ∈ s ↔ ∃ i,x ∈ a i)
    (h : ∀ (i : ι) (J : Set ι),J.Finite → Split P {x | x ∈ a i ∧ ∀ j ∈ J,x ∉ a j}) :
    Split P s := by
  classical
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat ι
  let d (i : ι) := k ⁻¹' Iio (k i)
  have t (i : ι) := h i (d i) (Set.Finite.preimage hk.injOn (finite_Iio _))
  refine Assembly.indexed _ t ?_ ?_
  · intro x;rw [m]
    constructor
    · rintro ⟨i,hi⟩
      have u : ∃ n, ∃ j,k j=n ∧ x∈a j := ⟨_,i,rfl,hi⟩
      obtain ⟨j,e,b⟩ := Nat.find_spec u
      refine ⟨j,b,?_⟩
      intro l hl w
      exact Nat.find_min u (e ▸ (show k l<k j from hl)) ⟨l,rfl,w⟩
    · exact fun ⟨i,r⟩ => ⟨i,r.1⟩
  · intro _ x i j hi hj
    exact hk (le_antisymm (le_of_not_gt (fun z => hi.2 j z hj.1))
      (le_of_not_gt (fun z => hj.2 i z hi.1)))

theorem finite_cut {X ι : Type} {s : Set X} {P : Set X → Prop}
    (h : Split P s) {a : ι → Set X} (g : ∀ i,Split P (a i)ᶜ)
    (m : ∀ l r,P l → P r → P (l ∩ r)) {J : Set ι} (t : J.Finite) :
    Split P {x | x ∈ s ∧ ∀ j ∈ J,x ∉ a j} := by
  induction J,t using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert i J _ _ ih =>
    have e : {x | x ∈ s ∧ ∀ j ∈ insert i J,x ∉ a j} =
        {x | x ∈ s ∧ ∀ j ∈ J,x ∉ a j} ∩ (a i)ᶜ := by
      ext x;simp;tauto
    rw [e];exact Assembly.inter m ih (g i)

theorem split_cover {X : Type} {s : Set X} {P : Set X → Prop}
    (m : ∀ l r,P l → P r → P (l ∩ r))
    (h : Cover (fun a => P a ∧ Split P aᶜ) s) : Split P s := by
  obtain ⟨ι,c,a,p,e,_⟩ := h
  let _ := c
  exact disjointize e (fun i _ t => finite_cut (Assembly.one (p i).1)
    (fun j => (p j).2) m t)

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.Assembly.bind
#print axioms ClosedSimilarity.Families.Assembly.on_or
#print axioms ClosedSimilarity.Families.Assembly.image
#print axioms ClosedSimilarity.Families.Assembly.inter
#print axioms ClosedSimilarity.Families.cover_union
#print axioms ClosedSimilarity.Families.disjointize
#print axioms ClosedSimilarity.Families.split_cover
