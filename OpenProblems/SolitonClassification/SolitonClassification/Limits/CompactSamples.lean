import SolitonClassification.Limits.ForceSize

/-! # A compactness estimate independent of the phase and the rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

abbrev SampleSpace := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ

def inputs (x y w e a b j : ℝ) : SampleSpace := ((x,y),(w,e),(a,b),j)

theorem compact_samples (L : ℝ) (f : SampleSpace → Wave) (c : Continuous f) :
    ∃ K : ℝ, 0<K ∧ ∀ x y w e a b j : ℝ, |x|≤L → |y|≤L → |w|≤L →
      |e|≤L → |a|≤L → |b|≤L → |j|≤L →
      ∀ t, |atPhase (f (inputs x y w e a b j)) t| ≤ K := by
  obtain ⟨K,v⟩ := (isCompact_closedBall (0:SampleSpace) L).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,fun x y w e a b j o s r u m n i t => ?_⟩
  have k : inputs x y w e a b j ∈ Metric.closedBall (0:SampleSpace) L := by
    simp only [Metric.mem_closedBall,dist_zero_right,inputs,Prod.norm_def,max_le_iff,
      Real.norm_eq_abs]
    exact ⟨⟨o,s⟩,⟨r,u⟩,⟨m,n⟩,i⟩
  rw [←Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans ((v _ k).trans (le_max_right _ _))

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.compact_samples
