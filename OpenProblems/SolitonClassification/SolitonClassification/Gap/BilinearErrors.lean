import SolitonClassification.Gap.MomentRates

/-! # The secular part of the impulse rate has a fixed sign. -/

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

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem impulse (t : ℝ) :
    |s.vI t-s.W t*(s.p.b*γ)|≤12*s.A.w t*s.err t*s.height t^2 := by
  have v := mul_le_mul (c.vw t) (c.y t) (abs_nonneg _) ((abs_nonneg _).trans (c.vw t))
  have z := mul_le_mul (c.w t).2 (c.vy t) (abs_nonneg _) (mul_pos two_pos (s.wp _)).le
  rw [s.impulse_rate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (c.wp t),Support.ew,Support.ey]
  linarith only [v,z]

theorem torque (t : ℝ) :
    |s.X t*((s.p.a-1)*γ)+s.Y t*(s.p.b*γ)|≤4*s.height t*|s.p.b| := by
  have a {x : ℝ} (i : |x|≤|s.p.b|) : |x*γ|≤|s.p.b| := by
    rw [abs_mul,abs_of_pos γ_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) gamma_one).trans i
  have u := mul_le_mul (c.x t) (a (Physical.defect s.p)) (abs_nonneg _) ((abs_nonneg _).trans (c.x t))
  have v := mul_le_mul (c.y t) (a le_rfl) (abs_nonneg _) ((abs_nonneg _).trans (c.y t))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (s.Y t)]
  linarith only [u,v]

theorem coupled (t : ℝ) :
    |s.X t*s.ex t+s.Y t*s.ey t|≤12*s.err t*s.height t^3 := by
  have u := mul_le_mul (c.x t) (c.vx t) (abs_nonneg _) ((abs_nonneg _).trans (c.x t))
  have v := mul_le_mul (c.y t) (c.vy t) (abs_nonneg _) ((abs_nonneg _).trans (c.y t))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,Support.ex,Support.ey]
  linarith only [u,v]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.impulse
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.coupled
