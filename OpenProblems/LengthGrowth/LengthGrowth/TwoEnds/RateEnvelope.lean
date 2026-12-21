import LengthGrowth.TwoEnds.ControlTransport

/-! # Temporal envelope for the nonlinear correction to either signed velocity -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

def ceiling (R : ℝ) := R * sizeAt R ^ 2

theorem ceiling_pos (p : 0 < R) : 0 < ceiling R := by
  have q := radius_pos R
  unfold ceiling sizeAt
  positivity

theorem Pair.scale {r p q : ℝ} (v : Pair r A p q) (z : ℝ) :
    Pair r (|z| * A) (z*p) (z*q) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left v.left (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left v.right (abs_nonneg _)
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left v.diff (abs_nonneg _)

theorem Strip.rate_envelope (S : Strip a η C) (ht : 0 ≤ t) :
    exp (η/2*t) * across mixed S t ≤ factor a.w (η/4) * ceiling S.R * fade (η/2) t := by
  have k := S.weight
  have v := S.absorb (by positivity : 0 < η/4) ht
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right v
    (show 0 ≤ sizeAt S.R^2 * fade (η/2) t from
      mul_nonneg (sq_nonneg _) (fade_pos _ _).le)).trans_eq (by unfold ceiling; ring))
  rw [across,mixed,amp,Gauge.small,fade,max_eq_left ht,
    show -(η/2/2)*t = -(η/4)*t by ring]
  have e : exp (η/2*t)*exp (-η*t) = exp (-(η/4)*t) ^ 2 := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  linear_combination S.len t * sizeAt S.R^2 * e

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.rate_envelope
