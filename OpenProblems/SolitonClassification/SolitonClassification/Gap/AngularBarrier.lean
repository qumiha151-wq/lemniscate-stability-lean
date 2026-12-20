import SolitonClassification.Gap.RatioRate

/-! # A bounded scalar function dominates both signs of the ratio derivative in the central band. -/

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

def guard (t : ℝ) := 3000*|s.p.b| *arctan (s.X t)+
  160000*(budget*s.ε/s.ν)*s.X t

def vg (t : ℝ) := 3000*|s.p.b| *(1/(1+s.X t^2)*s.vx t)+
  160000*(budget*s.ε/s.ν)*s.vx t

theorem guard_period : Function.Periodic s.guard s.l := by
  intro t
  rw [guard,guard,s.X_period t]

theorem guard_d (t : ℝ) : HasDerivAt s.guard (s.σ t*s.vg t) t := by
  apply (((s.X_d t).arctan.const_mul (3000*|s.p.b|)).add
    ((s.X_d t).const_mul (160000*(budget*s.ε/s.ν)))).congr_deriv
  rw [vg];ring

theorem load_pos : 0<budget*s.ε/s.ν := div_pos (mul_pos budget_pos s.ep) s.νp

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem guard_strict {t : ℝ} (h : |s.key t|≤s.ν/8) : |s.vk t|<s.vg t := by
  have i := c.away_rate h
  have m : (1:ℝ)/6≤1/(1+s.X t^2)*s.vx t := by
    rw [one_div,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
    unfold Support.sumSq at i
    linarith only [i,gamma_floor,sq_nonneg (s.Y t)]
  have a := mul_le_mul_of_nonneg_left m (abs_nonneg s.p.b)
  have b : 2085*s.height t^2 < 160000*s.vx t := by
    linarith only [i,c.below t,s.sq_one t]
  rw [Support.vg]
  apply (c.signed_rate t).trans_lt
  linarith only [a,abs_nonneg s.p.b,mul_lt_mul_of_pos_left b s.load_pos]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.guard_strict
