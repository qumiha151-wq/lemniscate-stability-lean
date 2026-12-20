import SolitonClassification.Gap.QuadraticShift

/-! # Transfer the stress and angle rates to the corrected variables. -/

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

open Exponential
namespace Support
variable (s : Support)

theorem angle_error (t : ℝ) : |s.vψ t+s.Y t/3|≤2*s.err t*s.height t := by
  obtain ⟨a,b⟩ := abs_le.mp (s.vψ_error t)
  obtain ⟨d,e⟩ := abs_le.mp (s.y_error t)
  apply abs_le.mpr
  constructor <;> linarith only [a,b,d,e,mul_pos (s.err_pos t) (s.hp t)]

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem shift (t : ℝ) : |s.W t*s.X t-s.A.w t*s.A.x t| ≤ 3*s.A.w t*s.err t*s.height t := by
  have a := mul_le_mul (s.w_error t) (c.x t) (abs_nonneg _) ((abs_nonneg _).trans (s.w_error t))
  have b := mul_le_mul_of_nonneg_left (s.x_error t) (s.wp t).le
  rw [show s.W t*s.X t-s.A.w t*s.A.x t=
    (s.W t-s.A.w t)*s.X t+s.A.w t*(s.X t-s.A.x t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (s.wp t)]
  linarith only [a,b]

theorem vw (t : ℝ) : |s.vw t+s.W t*(2*s.X t/3)|≤3*s.A.w t*s.err t*s.height t := by
  obtain ⟨i,j⟩ := abs_le.mp (c.shift t)
  obtain ⟨a,b⟩ := abs_le.mp (s.vw_error t)
  rw [abs_le]
  constructor <;> linarith only [i,j,a,b]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.vw
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.angle_error
