import SolitonClassification.Limits.RadialSpeed

/-! # Exact duration of radial motion, including countably many components -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def radialTimes (Y W : ℝ → ℂ) := {t | W t=0 ∧ Y t≠0}
def crossingTimes (W : ℝ → ℂ) := {t | W t≠0}

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem radial_measurable : MeasurableSet (radialTimes Y W) :=
  (isClosed_eq a.wc continuous_const).measurableSet.inter
    (isClosed_eq a.yc continuous_const).measurableSet.compl

theorem crossing_measurable : MeasurableSet (crossingTimes W) :=
  (isClosed_eq a.wc continuous_const).measurableSet.compl

theorem speed_ae : (fun x => |deriv (reach Y W) x|) =ᵐ[volume]
    (radialTimes Y W).indicator (fun _ => (1:ℝ)) := by
  filter_upwards [a.residual_velocity,a.interfaces_countable.ae_notMem volume] with x h j
  by_cases w : W x=0
  · by_cases y : Y x=0
    · rw [indicator_of_notMem (show x∉radialTimes Y W from fun m => m.2 y),
        (h ⟨y,w⟩).2.2.deriv,abs_zero]
    rw [indicator_of_mem (show x∈radialTimes Y W from ⟨w,y⟩)]
    exact a.changing (a.quiet_near w (reach_pos.mpr (.inl y)) j) (norm_pos_iff.mpr y)
  rw [indicator_of_notMem (show x∉radialTimes Y W from fun m => w m.1),
    (a.still (norm_pos_iff.mpr w)).deriv,abs_zero]

theorem variation_time (l : s≤t) :
    variationOnFromTo (reach Y W) univ s t = volume.real (Ioc s t ∩ radialTimes Y W) := by
  rw [variation_integral a.reach_lipschitz l,
    intervalIntegral.integral_congr_ae (a.speed_ae.mono fun _ i _ => i),
    intervalIntegral.integral_of_le l,setIntegral_indicator a.radial_measurable]
  simp

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.speed_ae
#print axioms ClosedSimilarity.Limits.Chain.variation_time
