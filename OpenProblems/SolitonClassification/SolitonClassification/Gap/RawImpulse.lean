import SolitonClassification.Gap.ImpulseMagnitude

/-! # Recover the uncorrected impulse at the full small scale -/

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


def j (t : ℝ) := s.A.w t*s.A.y t/s.ν
def energy (t : ℝ) := s.A.w t*(3*γ+s.A.x t^2+s.A.y t^2)

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c


theorem shift_y (t : ℝ) : |s.impulse t-s.A.w t*s.A.y t| ≤ 3*s.A.w t*s.err t*s.height t := by
  have a := mul_le_mul (s.w_error t) (c.y t) (abs_nonneg _) ((abs_nonneg _).trans (s.w_error t))
  have b := mul_le_mul_of_nonneg_left (s.y_error t) (s.wp t).le
  rw [Support.impulse,show s.W t*s.Y t-s.A.w t*s.A.y t=
    (s.W t-s.A.w t)*s.Y t+s.A.w t*(s.Y t-s.A.y t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (s.wp t)]
  linarith only [a,b]

theorem j_error (t : ℝ) : |s.j t-s.impulse t/s.ν| ≤ 3*s.cap*ceiling := by
  rw [Support.j,←sub_div,abs_div,abs_of_pos s.νp,div_le_iff₀ s.νp,abs_sub_comm]
  refine (c.shift_y t).trans ?_
  have h := mul_le_mul (s.rad_err t) (s.rh t)
    (mul_pos (s.rp t) (s.hp t)).le (mul_pos s.cap_pos s.νp).le
  rw [←s.eq t]
  linarith only [h]

end Calm

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem j_error (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).j (t n)-(s n).impulse (t n)/(s n).ν) atTop (𝓝 0) := by
  have l := (a.cap.const_mul 3).mul_const ceiling
  rw [mul_zero,zero_mul] at l
  exact tends_zero l fun n => (a.directed n).j_error _

theorem j_abs (t : ℕ → ℝ) :
    Tendsto (fun n => |(s n).j (t n)|) atTop (𝓝 (√(3*γ))) := by
  have l := (a.j_error t).abs
  rw [abs_zero] at l
  exact tends_by_sub (tends_zero l fun _ => abs_abs_sub_abs_le _ _) (a.magnitude t)

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.j_error
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.j_abs
