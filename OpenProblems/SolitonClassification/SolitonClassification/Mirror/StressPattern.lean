import SolitonClassification.Mirror.PeakNormalization

/-! # The limiting width on an arbitrary number of quarter turns -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def stripe (a t : ℝ) := width a (quarterMass a*t)
def ceilingW (a : ℝ) := max 1 (a^2)
def floorW (a : ℝ) := min 1 (a^2)

theorem stripe_bounds (a t : ℝ) : floorW a≤stripe a t ∧ stripe a t≤ceilingW a := by
  let x := anomaly a (quarterMass a*t)
  rw [stripe,width,weight,weight_sq]
  constructor
  · have y := min_le_left (1:ℝ) (a^2)
    have z := min_le_right (1:ℝ) (a^2)
    unfold floorW
    linear_combination cos x^2*y+sin x^2*z-min (1:ℝ) (a^2)*sin_sq_add_cos_sq x
  have y := le_max_left (1:ℝ) (a^2)
  have z := le_max_right (1:ℝ) (a^2)
  unfold ceilingW
  linear_combination cos x^2*y+sin x^2*z+max (1:ℝ) (a^2)*sin_sq_add_cos_sq x

variable {a : ℝ} (b : 0<a)
include b

theorem stripe_one : stripe a 1=a^2 := by
  rw [stripe,mul_one]
  exact congrArg (fun z : State => z.2.1.1) (orbit_quarter b)

theorem stripe_integer (n : ℕ) : stripe a n=axisMass n a := by
  rw [stripe,mul_comm]
  exact congrArg (fun z : State => z.2.1.1) (at_axis b n)

theorem stripe_repeat : Function.Periodic (stripe a) 2 := by
  intro t
  rw [stripe,mul_add,mul_comm (quarterMass a) 2,stripe]
  exact congrArg (fun z : State => z.2.1.1) (orbit_step b _)

theorem stripe_even (t : ℝ) : stripe a (-t)=stripe a t := by
  simp only [stripe,mul_neg,width,Oval.anomaly_neg b,weight,weight_sq,cos_neg,sin_neg,neg_sq]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.stripe_bounds
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.stripe_repeat
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.stripe_integer
