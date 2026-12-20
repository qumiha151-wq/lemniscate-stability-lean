import SolitonClassification.Ray.ProjectedZero

/-! # Signs on each face need only hold after the earlier equations have vanished -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem ordered_miranda {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (w : a≤b) (c : ContinuousOn F (Icc a b)) (rank : ι → ℕ)
    (h : ∀ x∈Icc a b, ∀ i, (∀ j, rank j<rank i → F x j=0) →
      (x i=a i → F x i≤0) ∧ (x i=b i → 0≤F x i)) :
    ∃ x∈Icc a b, F x=0 := by
  obtain ⟨x,u,p⟩ := projected_zero w c
  refine ⟨x,u,?_⟩
  funext i
  change F x i=0
  induction i using (measure rank).wf.induction with
  | h i prior =>
    obtain ⟨l,r⟩ := h x u i prior
    exact p _ l r

theorem simultaneous {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (w : a≤b) (c : ContinuousOn F (Icc a b)) (k : ι)
    (h : ∀ x∈Icc a b, ∀ i, (i≠k → F x k=0) →
      (x i=a i → F x i≤0) ∧ (x i=b i → 0≤F x i)) :
    ∃ x∈Icc a b, F x=0 := by
  classical
  apply ordered_miranda w c (fun i => if i=k then 0 else 1)
  exact fun x u i p => h x u i (fun v => p k (by simp [v]))

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.ordered_miranda
#print axioms ClosedSimilarity.Limits.Ray.simultaneous
