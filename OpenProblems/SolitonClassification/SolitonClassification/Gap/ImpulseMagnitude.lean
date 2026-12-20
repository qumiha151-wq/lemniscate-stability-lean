import SolitonClassification.Gap.MassLimit

/-! # The lower endpoint determines the absolute scaled impulse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem bottom_transverse :
    Tendsto (fun n => (s n).W (s n).bottom*(s n).Y (s n).bottom^2) atTop (𝓝 (3*γ)) := by
  have h := a.stationary_sq (fun n => (s n).bottom) fun n => (s n).stationary_bottom
  have v := ((a.mass (fun n => (s n).bottom)).sub h).sub (a.lost_bottom.mul_const (3*γ))
  rw [sub_zero,zero_mul,sub_zero] at v
  refine v.congr fun n => ?_
  unfold Support.mass Support.sumSq
  ring

theorem bottom_scaled :
    Tendsto (fun n => |(s n).impulse (s n).bottom/(s n).ν|) atTop (𝓝 (√(3*γ))) := by
  have h := a.bottom.mul a.bottom_transverse
  rw [one_mul] at h
  refine h.sqrt.congr fun n => ?_
  rw [←sqrt_sq_eq_abs (_/_),Support.impulse,div_pow,mul_pow]
  congr 1
  ring

theorem magnitude (t : ℕ → ℝ) :
    Tendsto (fun n => |(s n).impulse (t n)/(s n).ν|) atTop (𝓝 (√(3*γ))) := by
  have h := (a.impulse_diff t fun n => (s n).bottom).abs
  rw [abs_zero] at h
  exact tends_by_sub (tends_zero h fun _ => abs_abs_sub_abs_le _ _) a.bottom_scaled

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.bottom_scaled
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.magnitude
