import SolitonClassification.Gap.BoundedTurn

/-! # Uniform oscillations, including the small impulse divided by the stress floor -/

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

theorem diff_zero {f : ℕ → ℝ → ℝ}
    (h : ∀ t : ℕ → ℝ, Tendsto (fun n => f n (t n)-f n 0) atTop (𝓝 0)) (t u : ℕ → ℝ) :
    Tendsto (fun n => f n (t n)-f n (u n)) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_zero] using (h t).sub (h u)

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem mass_diff (t u : ℕ → ℝ) :
    Tendsto (fun n => (s n).mass (t n)-(s n).mass (u n)) atTop (𝓝 0) := by
  apply diff_zero (f := fun n => (s n).mass) _ t u
  intro x
  exact a.vary a.L (fun n => (s n).tollL_pos.le) (fun n => (a.directed n).mass_variation (x n))

theorem impulse_diff (t u : ℕ → ℝ) :
    Tendsto (fun n => (s n).impulse (t n)/(s n).ν-(s n).impulse (u n)/(s n).ν)
      atTop (𝓝 0) := by
  apply diff_zero (f := fun n y => (s n).impulse y/(s n).ν) _ t u
  intro x
  apply a.vary a.J (fun n => (s n).tollJ_pos.le)
  intro n
  rw [←sub_div,abs_div,abs_of_pos (s n).νp,div_le_iff₀ (s n).νp,mul_right_comm]
  exact (a.directed n).impulse_variation (x n)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.mass_diff
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.impulse_diff
