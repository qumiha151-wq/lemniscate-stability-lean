import SolitonClassification.Gap.CalmSupport

/-! # Two slow scalar quantities, their periodicity and natural bounds. -/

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

def sumSq (t : ℝ) := 3*γ+s.X t^2+s.Y t^2
def mass (t : ℝ) := s.W t*s.sumSq t
def impulse (t : ℝ) := s.W t*s.Y t

theorem sq_one (t : ℝ) : 1≤s.sumSq t := by
  rw [sumSq]; nlinarith only [gamma_floor,sq_nonneg (s.X t),sq_nonneg (s.Y t)]

theorem mass_period : Function.Periodic s.mass s.l := by
  intro t
  rw [mass,mass,sumSq,sumSq,s.X_period t,s.Y_period t,s.W_period t]

theorem impulse_period : Function.Periodic s.impulse s.l := by
  intro t
  rw [impulse,impulse,s.W_period t,s.Y_period t]

end Support

theorem three_sq (x y : ℝ) :
    (2*(1+|x|+|y|))^2≤12*(3*γ+x^2+y^2) := by
  nlinarith only [sq_nonneg (1-|x|),sq_nonneg (1-|y|),sq_nonneg (|x|-|y|),
    sq_abs x,sq_abs y,gamma_floor]

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem below (t : ℝ) : s.height t^2≤12*s.sumSq t :=
  (pow_le_pow_left₀ (s.hp _).le (c.h _) 2).trans (three_sq _ _)

theorem above (t : ℝ) : s.sumSq t≤11*s.height t^2 := by
  have u := sq_le_sq.mpr ((c.x t).trans (le_abs_self _))
  have v := sq_le_sq.mpr ((c.y t).trans (le_abs_self _))
  rw [Support.sumSq]
  nlinarith only [u,v,gamma_one,s.one_height t,sq_nonneg (s.height t-1)]

theorem mass_pos (t : ℝ) : 0<s.mass t := mul_pos (c.wp t) (one_pos.trans_le (s.sq_one t))

theorem mass_le (t : ℝ) : s.mass t≤22*ceiling^2 := by
  have y := mul_le_mul (c.w t).2 (c.above t) (one_pos.trans_le (s.sq_one t)).le
    (mul_pos two_pos (s.wp t)).le
  rw [Support.mass]
  linarith only [s.wh t,y]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.below
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.above
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.mass_le
