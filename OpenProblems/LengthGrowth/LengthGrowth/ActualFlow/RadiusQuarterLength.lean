import LengthGrowth.ActualFlow.AveragingRadius
import LengthGrowth.ActualFlow.GrowthEquivalence

noncomputable section
namespace LengthGrowth.ActualFlow.ForwardImmersion
open LengthGrowth.AveragedEnergy

def HasBoundedRadiusEnergy (c : ForwardImmersion) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t,
    let γ := (c.regularPositionAt ht).closedFrenetCurve
    weightedEnergy γ (radius γ) 1 ≤ M

/-- A scale-invariant bound on the integral of bending density times
averaging radius suffices for the sharp fourth-root length estimate. -/
theorem quarter_length_of_radius_energy (c : ForwardImmersion) (flow : c.IsNormalFEF)
    (bound : c.HasBoundedRadiusEnergy) : c.HasQuarterLengthBound := by
  obtain ⟨M,hM,h⟩ := bound
  obtain ⟨C,hC,cap⟩ := c.decay_from_radius_weight flow
    (β := 1) one_pos (by norm_num) hM h
  apply c.quarter_length_of_quarter_energy flow
  refine ⟨C,hC,?_⟩
  intro t ht
  have nn : 0 ≤ 1+t := by positivity
  have pow : FreeElasticScalar.fourthRoot (1+t) = (1+t)^(1/4:ℝ) := by
    rw [FreeElasticScalar.fourthRoot,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul nn]
    norm_num
  rw [pow,div_eq_mul_inv,← Real.rpow_neg nn]
  have h := cap t ht
  norm_num at h
  exact h

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_radius_energy
