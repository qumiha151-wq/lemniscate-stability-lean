import SolitonClassification.Limits.PeriodicMoments

/-! # An exact arclength density on a chain including the residual set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def chainSpeed (Y W : ℝ → ℂ) (x : ℝ) :=
  (crossingTimes W).indicator (fun _ => γ) x + (radialTimes Y W).indicator (fun _ => (1:ℝ)) x

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem velocity_norm :
    (fun x => ‖deriv Y x‖) =ᵐ[volume] chainSpeed Y W := by
  filter_upwards [a.residual_velocity,a.interfaces_countable.ae_notMem volume] with x i u
  unfold chainSpeed
  by_cases w : W x=0
  · rw [indicator_of_notMem (show x∉crossingTimes W from fun m => m w),zero_add]
    by_cases j : Y x=0
    · rw [indicator_of_notMem (show x∉radialTimes Y W from fun m => m.2 j),
        (i ⟨j,w⟩).1.deriv,norm_zero]
    rw [indicator_of_mem (show x∈radialTimes Y W from ⟨w,j⟩)]
    exact (a.radial (a.quiet_near w (reach_pos.mpr (.inl j)) u) (norm_pos_iff.mpr j)).2.1
  rw [indicator_of_mem (show x∈crossingTimes W from w),
    indicator_of_notMem (show x∉radialTimes Y W from fun m => w m.1),add_zero]
  exact a.speed (norm_pos_iff.mpr w)

theorem path_length (l : s≤t) :
    IntervalIntegrable (chainSpeed Y W) volume s t ∧
    (∫ x in s..t, chainSpeed Y W x) =
      γ*volume.real (Ioc s t ∩ crossingTimes W) + variationOnFromTo (reach Y W) univ s t := by
  have j : IntervalIntegrable ((crossingTimes W).indicator (fun _ => γ)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr
      (continuous_const.integrableOn_Ioc.indicator a.crossing_measurable)
  have k : IntervalIntegrable ((radialTimes Y W).indicator (fun _ => (1:ℝ))) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr
      (continuous_const.integrableOn_Ioc.indicator a.radial_measurable)
  refine ⟨j.add k,?_⟩
  unfold chainSpeed
  rw [intervalIntegral.integral_add j k,intervalIntegral.integral_of_le l,
    intervalIntegral.integral_of_le l,setIntegral_indicator a.crossing_measurable,
    setIntegral_indicator a.radial_measurable,a.variation_time l]
  simp [mul_comm γ]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.velocity_norm
#print axioms ClosedSimilarity.Limits.Chain.path_length
