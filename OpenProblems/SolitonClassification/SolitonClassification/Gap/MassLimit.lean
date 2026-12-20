import SolitonClassification.Gap.EndpointMass

/-! # Identification of the slow mass from the upper endpoint -/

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

theorem top_Y : Tendsto (fun n => (s n).Y (s n).top) atTop (𝓝 0) := by
  have h := (a.impulse fun n => (s n).top).div a.top one_ne_zero
  rw [zero_div] at h
  exact h.congr fun n => mul_div_cancel_left₀ _ ((a.directed n).wp _).ne'

theorem top_mass : Tendsto (fun n => (s n).mass (s n).top) atTop (𝓝 (3*γ)) := by
  have h := a.stationary_sq (fun n => (s n).top) (fun n => (s n).stationary_top)
  have l := ((a.top.mul_const (3*γ)).add h).add (a.top.mul (a.top_Y.pow 2))
  norm_num at l
  refine l.congr fun n => ?_
  rw [Support.mass,Support.sumSq,mul_add,mul_add]

theorem mass (t : ℕ → ℝ) : Tendsto (fun n => (s n).mass (t n)) atTop (𝓝 (3*γ)) :=
  tends_by_sub (a.mass_diff t _) a.top_mass

theorem lost_bottom : Tendsto (fun n => (s n).W (s n).bottom) atTop (𝓝 0) := by
  have h := a.bottom.mul (a.thin.pow 2)
  norm_num at h
  exact h.congr fun n => div_mul_cancel₀ _ (pow_ne_zero _ (s n).νp.ne')

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.mass
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.lost_bottom
