import SolitonClassification.Gap.RelativeTime

/-! # Control of rate defects relative to angular time, including rotation -/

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

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem transverse_bound (t : ℝ) : s.ν≤160* |s.Y t| := by
  calc
    _ ≤ s.ν*s.height t := le_mul_of_one_le_right s.νp.le (s.one_height _)
    _ ≤ 160*s.rad t* |s.Y t| := d.vertical _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [s.high t]) (abs_nonneg _)

theorem rate_bound {t u : ℝ} (h : |u|≤3*s.err t*s.height t^2) :
    |s.ν*u|≤480*ceiling*s.cap* |s.Y t| := by
  rw [abs_mul,abs_of_pos s.νp]
  have r := mul_le_mul (d.relative t) (s.vh t)
    (mul_pos s.νp (s.hp _)).le (mul_nonneg (mul_pos (by norm_num) s.cap_pos).le (abs_nonneg _))
  linarith only [r,mul_le_mul_of_nonneg_left h s.νp.le]

theorem force_bound (t : ℝ) {u : ℝ} (h : |u|≤|s.p.b|) :
    |s.ν*(u*γ)/s.Y t| ≤ 160*γ* |s.p.b| := by
  rw [abs_div,abs_mul,abs_mul,abs_of_pos s.νp,abs_of_pos γ_pos,
    div_le_iff₀ (abs_pos.mpr (d.y_ne t))]
  have z := mul_le_mul (d.transverse_bound t) h (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right z γ_pos.le]

end Directed

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem force {u : ℕ → ℝ} (h : ∀ n, |u n|≤|(s n).p.b|) (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).ν*(u n*γ)/(s n).Y (t n)) atTop (𝓝 0) := by
  have i := a.step.small.const_mul (160*γ)
  rw [mul_zero] at i
  exact tends_zero i fun n => (a.directed n).force_bound _ (h n)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.rate_bound
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.force
