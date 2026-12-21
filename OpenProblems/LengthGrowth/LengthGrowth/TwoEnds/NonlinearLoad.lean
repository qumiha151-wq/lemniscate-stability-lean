import LengthGrowth.TwoEnds.CenterGain

/-! # Combining the six terms with the correct sign on either side -/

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
namespace Wing
variable (P : Wing l a.w η C)

def oriented (x : Sources) : Forcing := P.sign • P.centerLoad x

def nonlinear (x : Sources) : Forcing := P.terms x + P.oriented x

theorem sign_square : P.sign * P.sign = 1 := by
  rw [← sq,← sq_abs,P.unit,one_pow]

theorem cancel_weight (t : ℝ) :
    P.sign * exp (-η*t) * (P.sign * exp (η*t)) = 1 := by
  rw [mul_mul_mul_comm,P.sign_square,one_mul,← exp_add,neg_mul,neg_add_cancel,exp_zero]

end Wing
namespace Gauge

theorem gain_nonlinear (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) :
    Gain 2 (fun (S : Strip a η C) => S.P.nonlinear) := by
  have v := gain_center h k c
  have j : Gain 2 (fun (S : Strip a η C) => S.P.oriented) := by
    obtain ⟨A,b,e⟩ := v.bound
    refine ⟨fun S => ?_,fun S x hx => ?_,A,b,fun S x y hx hy => ?_⟩
    · rw [Wing.oriented,S.P.center_zero,smul_zero]
    · rw [Wing.oriented,map_smul,S.center_real hx]
    · rw [Wing.oriented,Wing.oriented,← smul_sub,norm_smul,Real.norm_eq_abs,S.P.unit,one_mul]
      exact e S x y hx hy
  exact (gain_terms h k c).add j

namespace Strip
variable (S : Strip a η C)

theorem oriented_value (hx : S.In x) :
    Value S.len (S.P.oriented x) (fun t s => S.P.sign * exp (η*t) * S.P.extra x t s) := by
  filter_upwards [S.center_value hx,Lp.coeFn_smul S.P.sign (S.P.centerLoad x)] with t p q
  filter_upwards [p,Lp.coeFn_smul S.P.sign (S.P.centerLoad x t)] with s i j hs
  rw [Wing.oriented,q,Pi.smul_apply,j,Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,
    i hs,mul_assoc]

theorem nonlinear_value (hx : S.In x) :
    Value S.len (S.P.nonlinear x) (fun t s =>
      S.P.sign * exp (η*t) * S.P.remainder x t s (S.P.jet x t s)) := by
  refine ((terms_value S hx).add (S.oriented_value hx)).congr ?_
  intro t _ s _ _
  rw [Wing.remainder,S.P.product_jet,mul_add,← mul_assoc,
    mul_comm (S.P.sign * exp (η*t)) (S.P.sign * exp (-η*t)),S.P.cancel_weight,one_mul]

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.gain_nonlinear
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.nonlinear_value
