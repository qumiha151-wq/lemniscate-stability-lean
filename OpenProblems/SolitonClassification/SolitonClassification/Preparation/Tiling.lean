import SolitonClassification.Preparation.Labels

/-! # Finite disjoint partitions -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

/-- A finite disjoint partition with a prescribed property on each part. -/
def Tiles {X : Type} (P : Set X → Prop) (s : Set X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : ι → Set X), (∀ i, P (a i)) ∧
    (∀ x, x ∈ s ↔ ∃ i, x ∈ a i) ∧
    (∀ (x : X) (i j : ι), x ∈ a i → x ∈ a j → i=j)

namespace Tiles

variable {X : Type} {s : Set X} {P Q : Set X → Prop}

theorem one (p : P s) : Tiles P s := by
  exact ⟨Unit,inferInstance,fun _ => s,fun _ => p,by simp,fun _ _ _ _ _ => rfl⟩

theorem empty : Tiles P (∅ : Set X) := by
  exact ⟨Empty,inferInstance,fun _ => ∅,fun i => i.elim,by simp,fun _ i => i.elim⟩

theorem mono (h : Tiles P s) (m : ∀ t ⊆ s, P t → Q t) : Tiles Q s := by
  obtain ⟨ι,c,a,i,j,k⟩ := h
  exact ⟨ι,c,a,fun r => m _ (fun x hx => (j x).mpr ⟨r,hx⟩) (i r),j,k⟩

theorem bind (h : Tiles P s) (m : ∀ t ⊆ s, P t → Tiles Q t) :
    Tiles Q s := by
  obtain ⟨ι,c,a,i,j,k⟩ := h
  have w (r : ι) := m _ (fun x hx => (j x).mpr ⟨r,hx⟩) (i r)
  choose κ g b B J K using w
  let : Finite ι := c
  let : ∀ r, Finite (κ r) := g
  refine ⟨Sigma κ,inferInstance,fun t => b t.1 t.2,fun t => B t.1 t.2,?_,?_⟩
  · intro x;rw [j]
    exact ⟨fun ⟨r,hr⟩ => ((J r x).mp hr).elim (fun l hl => ⟨⟨r,l⟩,hl⟩),
      fun ⟨⟨r,l⟩,hl⟩ => ⟨r,(J r x).mpr ⟨l,hl⟩⟩⟩
  · rintro x ⟨r,l⟩ ⟨r',l'⟩ hl hl'
    have e := k x r r' ((J r x).mpr ⟨l,hl⟩) ((J r' x).mpr ⟨l',hl'⟩)
    subst r'
    exact congrArg (Sigma.mk r) (K r x l l' hl hl')

end Tiles

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

namespace Tiles

variable {X Y : Type} {s t : Set X} {P Q : Set X → Prop}

theorem indexed {ι : Type} [Finite ι] (a : ι → Set X) (h : ∀ i, Tiles P (a i))
    (m : ∀ x,x∈s ↔ ∃ i,x∈a i)
    (d : ∀ x i j,x∈a i → x∈a j → i=j) : Tiles P s :=
  (show Tiles (Tiles P) s from ⟨ι,inferInstance,a,h,m,d⟩).bind (fun _ _ z => z)

theorem on_or (p : Tiles P s) (q : Tiles P t) (m : Disjoint s t) :
    Tiles P (s ∪ t) := by
  apply indexed (fun b : Bool => if b then s else t)
  · intro b;cases b
    · exact q
    · exact p
  · intro x;simp [or_comm]
  · intro x i j a b
    have r : x∈s → x∈t → False := fun l h => Set.disjoint_left.mp m l h
    cases i <;> cases j
    · rfl
    · exact (r b a).elim
    · exact (r a b).elim
    · rfl

theorem image (p : Tiles P s) {f : X → Y} {R : Set Y → Prop}
    (i : InjOn f s) (h : ∀ t ⊆ s,P t → R (f '' t)) : Tiles R (f '' s) := by
  obtain ⟨ι,c,a,b,d,e⟩ := p
  have sub (j : ι) : a j ⊆ s := fun x hx => (d x).mpr ⟨j,hx⟩
  refine ⟨ι,c,fun j => f '' a j,fun j => h _ (sub j) (b j),?_,?_⟩
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := (d x).mp hx
      exact ⟨j,x,hj,rfl⟩
    · rintro ⟨j,x,hx,rfl⟩;exact ⟨x,sub j hx,rfl⟩
  · rintro _ j l ⟨x,hx,rfl⟩ ⟨y,hy,r⟩
    exact e x j l hx (i (sub l hy) (sub j hx) r ▸ hy)

end Tiles

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

namespace Tiles
variable {X Y : Type} {s t : Set X} {P Q : Set X → Prop}

theorem select (p : Tiles P s) (m : t ⊆ s) (d : ∀ A ⊆ s,P A → UniformOn (·∈t) A)
    (h : ∀ A ⊆ t,P A → Q A) : Tiles Q t := by
  obtain ⟨ι,c,a,b,g,e⟩ := p
  have sub (i : ι) : a i ⊆ s := fun x hx => (g x).mpr ⟨i,hx⟩
  let J := {i : ι // a i ⊆ t}
  let _ := c
  refine ⟨J,inferInstance,fun i => a i.1,fun i => h _ i.2 (b _),?_,?_⟩
  · intro x
    constructor
    · intro w
      obtain ⟨i,r⟩ := (g _).mp (m w)
      exact ⟨⟨i,fun _ k => (d _ (sub i) (b i) _ r _ k).mp w⟩,r⟩
    · rintro ⟨i,w⟩;exact i.2 w
  · exact fun x i j l r => Subtype.ext (e _ _ _ l r)

theorem lift_prod (p : Tiles P s) (u : Set Y) {R : Set (X × Y) → Prop}
    (h : ∀ A ⊆ s,P A → Tiles R (A ×ˢ u)) : Tiles R (s ×ˢ u) := by
  obtain ⟨ι,c,a,b,g,e⟩ := p
  let _ := c
  refine indexed (fun i => a i ×ˢ u)
    (fun i => h _ (fun _ w => (g _).mpr ⟨i,w⟩) (b i)) ?_ ?_
  · intro z; simp only [mem_prod,g,exists_and_right]
  · exact fun z i j v w => e _ _ _ v.1 w.1

end Tiles

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

/-- Use the first region containing each point. All earlier regions
are tested simultaneously with the defining equations. -/
theorem Tiles.disjointize {X ι : Type} [Finite ι] {s : Set X} {P : Set X → Prop}
    {a : ι → Set X} (m : ∀ x,x ∈ s ↔ ∃ i,x ∈ a i)
    (h : ∀ (i : ι) (J : Set ι),J.Finite → Tiles P {x | x ∈ a i ∧ ∀ j ∈ J,x ∉ a j}) :
    Tiles P s := by
  classical
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat ι
  let d (i : ι) := k ⁻¹' Iio (k i)
  have t (i : ι) := h i (d i) (Set.Finite.preimage hk.injOn (finite_Iio _))
  refine Tiles.indexed _ t ?_ ?_
  · intro x;rw [m]
    constructor
    · rintro ⟨i,hi⟩
      have u : ∃ n, ∃ j,k j=n ∧ x∈a j := ⟨_,i,rfl,hi⟩
      obtain ⟨j,e,b⟩ := Nat.find_spec u
      refine ⟨j,b,?_⟩
      intro l hl w
      exact Nat.find_min u (e ▸ (show k l<k j from hl)) ⟨l,rfl,w⟩
    · exact fun ⟨i,r⟩ => ⟨i,r.1⟩
  · intro x i j hi hj
    exact hk (le_antisymm (le_of_not_gt (fun z => hi.2 j z hj.1))
      (le_of_not_gt (fun z => hj.2 i z hi.1)))

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Tiles.one
#print axioms ClosedSimilarity.Preparation.Tiles.empty
#print axioms ClosedSimilarity.Preparation.Tiles.mono
#print axioms ClosedSimilarity.Preparation.Tiles.bind
#print axioms ClosedSimilarity.Preparation.Tiles.indexed
#print axioms ClosedSimilarity.Preparation.Tiles.on_or
#print axioms ClosedSimilarity.Preparation.Tiles.image
#print axioms ClosedSimilarity.Preparation.Tiles.select
#print axioms ClosedSimilarity.Preparation.Tiles.lift_prod
#print axioms ClosedSimilarity.Preparation.Tiles.disjointize
