import LengthGrowth.TwoEnds.SlopeIntegral

/-! # Pointwise in time, the center forcing costs no extra square root of length -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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

namespace Strip
variable (S : Strip a η C)

theorem core_cont (hx : S.In x) : Continuous (Function.uncurry (S.P.extra x)) :=
  (centerTerm S.front S.weight S.cost).cont S x hx

theorem core_out (x : Sources) (t s : ℝ) (hs : S.len t ≤ s) : S.P.extra x t s = 0 := by
  have r := S.length t
  erw [Wing.extra,← iteratedDeriv_one,Chart.flat_jet a r (by linarith : S.len t/5 < s)
    (by decide),zero_mul]

theorem core_cap (t : ℝ) (p : NormCap (S.len t) A (deriv (truncated a (S.len t))))
    (q : PointCap (S.len t) B (S.P.pairTerm x t - S.P.pairTerm y t)) :
    endNorm (S.len t) (S.P.extra x t - S.P.extra y t) ≤ B*A := by
  have e : S.P.extra x t - S.P.extra y t =
      (S.P.pairTerm x t - S.P.pairTerm y t) * deriv (truncated a (S.len t)) := by
    funext r
    simp only [Pi.sub_apply,Pi.mul_apply,Wing.extra,Strip.len]
    ring
  rw [e]
  exact (q.act p).bound

theorem core_envelope (ht : 0 ≤ t) :
    exp (η*t) * across square S t ≤ factor a.w (η/2) * ceiling S.R * fade η t := by
  have k := S.weight
  have v := S.absorb (by positivity : 0 < η/2) ht
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right v
    (show 0 ≤ sizeAt S.R^2 * fade η t from
      mul_nonneg (sq_nonneg _) (fade_pos _ _).le)).trans_eq (by unfold ceiling; ring))
  rw [across,square,Gauge.small,fade,max_eq_left ht]
  have e : exp (η*t)*exp (-η*t)^2 = exp (-(η/2)*t)^2 := by
    rw [sq,sq,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  linear_combination S.len t * sizeAt S.R^2 * e

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.core_cap
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.core_envelope
