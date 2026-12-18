import SolitonClassification.Moduli.Levels

/-! # Locally finite classification and energy levels -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

def Controlled (S : Set Signature) (A : ShellTable S) :=
  ∀ B : ℝ,{i | ∃ p∈A.part i,action p≤B}.Finite

/-- One set of labels works at every bound, including integer endpoints.
In an image chart equality of parameters is equivalent to geometric
equivalence. In the directed table the traversal count is retained. -/
theorem locally_finite_classification :
    ∃ (A : ShellTable {p | Canonical p}) (B : ShellTable base) (C : ShellTable portraits),
      Controlled _ A ∧ Controlled _ B ∧ Controlled _ C ∧
      (∀ p,Canonical p ↔ ∃! r,A.value r=p) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r,Describes (A.value r) c) ∧
      (∀ c,Images.Recurs c ↔ ∃! r,Describes (A.value r) c) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r,Traverses (Shooting.cut (B.value r)) c) ∧
      (∀ T,realized T ↔ ∃! r,Related (drawing (C.value r)) T) ∧
      (∀ r,realized (drawing (C.value r))) ∧
      (∀ r s,Related (drawing (C.value r)) (drawing (C.value s)) ↔ r=s) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r,LiesIn c (Shooting.cut (C.value r))) := by
  obtain ⟨A⟩ := directed_tests.table
  obtain ⟨B⟩ := primitive_tests.table
  obtain ⟨C⟩ := image_tests.table
  exact ⟨A,B,C,A.below directed_tests,B.below primitive_tests,C.below image_tests,
    table_classification A B C⟩

theorem energy_classification (c : ℝ) :
    Tiles (Box 3) (fiber {p | Canonical p} c) ∧
    Tiles (Box 3) (fiber base c) ∧ Tiles (Box 3) (fiber portraits c) ∧
    {p | p∈fiber portraits c ∧ ¬Deforms (fiber portraits c) p}.Finite ∧
    ((fiber portraits c).Countable ↔ (fiber portraits c).Finite) ∧
    (∃ (ι : Type) (_ : Finite ι) (l r : ι → ℝ),
      (∀ i,l i≤r i) ∧ energies c=⋃ i,Icc (l i) (r i)) :=
  ⟨directed_tests.energy_slice c,primitive_tests.energy_slice c,image_tests.energy_slice c,
    deformations_at_energy c,rigid_energy_fiber c,compact_spectrum c⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.locally_finite_classification
#print axioms ClosedSimilarity.Preparation.energy_classification
