import SolitonClassification.Moduli.Rigidity

/-! # Finite exceptions and a global partition by length -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A : Set E} {n : ℕ}

theorem RegularThrough.mono {p : E} (w : RegularThrough A p) (h : A ⊆ S) :
    RegularThrough S p := by
  obtain ⟨g,a,i,z,m,r⟩ := w
  exact ⟨g,a,i,z,fun t => h (m t),r⟩

namespace Tiles

variable [CompleteSpace E]

/-- Each exceptional point has to lie in a singleton box. One point
per box therefore gives a finite set containing all exceptions. -/
theorem regular_exceptions (b : Tiles (Box n) S) :
    {p | p∈S ∧ ¬RegularThrough S p}.Finite := by
  obtain ⟨ι,c,B,h,m,_⟩ := b
  let _ := c
  have exists_point (i : ι) : ∃ p,p∈B i := (h i).nonempty
  choose f hf using exists_point
  apply (finite_range f).subset
  rintro p ⟨k,e⟩
  obtain ⟨i,j⟩ := (m p).mp k
  have d : B i ⊆ S := fun x l => (m x).mpr ⟨i,l⟩
  have a : (B i).Subsingleton := by
    by_contra u
    exact e (((h i).regular u p j).mono d)
  exact ⟨i,a (hf i) j⟩

/-- An infinite family already contains an injective regular analytic
curve defined on the whole real line. -/
theorem finite_or_regular (b : Tiles (Box n) S) :
    S.Finite ∨ ∃ g : ℝ → E,ContDiff ℝ ω g ∧ Function.Injective g ∧
      (∀ t,g t∈S) ∧ ∀ t,deriv g t≠0 := by
  by_cases k : ∃ p∈S,RegularThrough S p
  · obtain ⟨_,_,g,a,i,_,m,r⟩ := k
    exact Or.inr ⟨g,a,i,m,r⟩
  · exact Or.inl (b.regular_exceptions.subset fun p j => ⟨j,fun w => k ⟨p,j,w⟩⟩)

theorem finite_of_countable (b : Tiles (Box n) S) (k : S.Countable) :
    S.Finite := by
  rcases b.finite_or_regular with f|⟨g,_,i,m,_⟩
  · exact f
  · let _ := k.to_subtype
    have z : Function.Injective (fun t => (⟨g t,m t⟩ : S)) :=
      fun _ _ e => i (congrArg Subtype.val e)
    exact (not_countable z.countable).elim

theorem countable_iff_finite (b : Tiles (Box n) S) :
    S.Countable ↔ S.Finite :=
  ⟨b.finite_of_countable,fun h => h.countable⟩

end Tiles

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments

def shell (S : Set Signature) (n : ℕ) :=
  {p | p∈S ∧ (n:ℝ)≤p 0 ∧ p 0 < (n:ℝ)+1}

/-- A single disjoint catalogue for all lengths. Each bounded length
range meets only finitely many entries of this same catalogue. -/
structure ShellTable (S : Set Signature) where
  Index : Type
  count : Countable Index
  part : Index → Set Signature
  piece : ∀ i,Box 4 (part i)
  level : Index → ℕ
  inside : ∀ i,part i ⊆ shell S (level i)
  onto : ∀ p,p∈S ↔ ∃! i,p∈part i
  finite : ∀ M : ℝ,{i | ∃ p∈part i,p 0≤M}.Finite

variable {S : Set Signature}

namespace ShellTable

variable (A : ShellTable S) {i j : A.Index} {p : Signature}

theorem nonempty (i : A.Index) : (A.part i).Nonempty :=
  (A.piece i).nonempty

theorem valid (e : p∈A.part i) : p∈S := (A.inside i e).1

theorem unique (e : p∈A.part i) (g : p∈A.part j) : i=j :=
  ((A.onto p).mp (A.valid e)).unique e g

theorem floor_level (e : p∈A.part i) : ⌊p 0⌋₊=A.level i := by
  have d := (A.inside i e).2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans d.1)).mpr d

end ShellTable

/-- Choose the disjoint partition once on each half-open length
interval. The integer part of the period recovers the interval even
at an integer endpoint. -/
theorem shell_table (pos : ∀ p∈S,0<p 0)
    (parts : ∀ n,Tiles (Box 4) (shell S n)) : Nonempty (ShellTable S) := by
  unfold Tiles at parts
  choose ι c a b k j using parts
  let _ : ∀ n,Finite (ι n) := c
  have sub (n : ℕ) (i : ι n) : a n i ⊆ shell S n :=
    fun p e => (k n p).mpr ⟨i,e⟩
  refine ⟨⟨Sigma ι,inferInstance,fun z => a z.1 z.2,fun z => b z.1 z.2,
    fun z => z.1,fun z => sub z.1 z.2,?_,?_⟩⟩
  · intro p
    constructor
    · intro h
      let n := ⌊p 0⌋₊
      have v : p∈shell S n := ⟨h,Nat.floor_le (pos p h).le,Nat.lt_floor_add_one _⟩
      obtain ⟨i,e⟩ := (k n p).mp v
      refine ⟨⟨n,i⟩,e,?_⟩
      rintro ⟨m,t⟩ w
      have l : n=m := (Nat.floor_eq_iff (pos p h).le).mpr (sub m t w).2
      subst m
      exact congrArg (Sigma.mk n) (j n p t i w e)
    · rintro ⟨⟨n,i⟩,e,_⟩
      exact (sub n i e).1
  · intro M
    have f : (⋃ n∈Iic ⌊M⌋₊,range (Sigma.mk n : ι n → Sigma ι)).Finite :=
      (finite_Iic _).biUnion (fun n _ => finite_range _)
    apply f.subset
    rintro ⟨n,i⟩ ⟨p,h,l⟩
    exact mem_iUnion₂.mpr ⟨n,Nat.le_floor ((sub n i h).2.1.trans l),mem_range_self i⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.RegularThrough.mono
#print axioms ClosedSimilarity.Preparation.Tiles.regular_exceptions
#print axioms ClosedSimilarity.Preparation.Tiles.finite_or_regular
#print axioms ClosedSimilarity.Preparation.Tiles.finite_of_countable
#print axioms ClosedSimilarity.Preparation.Tiles.countable_iff_finite
#print axioms ClosedSimilarity.Preparation.ShellTable.nonempty
#print axioms ClosedSimilarity.Preparation.ShellTable.valid
#print axioms ClosedSimilarity.Preparation.ShellTable.unique
#print axioms ClosedSimilarity.Preparation.ShellTable.floor_level
#print axioms ClosedSimilarity.Preparation.shell_table
