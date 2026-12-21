import LengthGrowth.TwoEnds.BoundaryChain

/-! # Intrinsic representation and joint continuity of the anchored flux -/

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

open Grid

open Arc
variable {p q r : ℝ → ℝ}

def energy (h p : ℝ) := p^2 + (1-h^4)/2

def inside (x : Sources) (t s : ℝ) :=
  P.J x t s * energy (P.curvature x t s) (P.slope x t s)

theorem slope_eq (x : Sources) (k : Shape.Allowed (lengthAt l a.w t) (P.move x t)) (s : ℝ) :
    P.slope x t s =
      (deriv (truncated a (lengthAt l a.w t)) s + P.low x 1 t s) * (P.J x t s)⁻¹ := by
  have v := fixed_profile a k.length (P.move x t) s 0
  rw [iteratedDeriv_one] at v
  rw [slope,invJ,J,add_mul,mul_comm (deriv _ _),v,mul_comm (P.low _ _ _ _)]

theorem inside_eq (x : Sources) (k : Shape.Allowed (lengthAt l a.w t) (P.move x t)) (s : ℝ) :
    let K := truncated a (lengthAt l a.w t)
    Chart.density (K s) (deriv K s) (P.low x 0 t s) (P.low x 1 t s) (P.J x t s) =
      P.inside x t s := by
  intro K
  have j : P.J x t s ≠ 0 := k.nonzero s
  rw [inside,P.slope_eq x k,energy,curvature,Chart.density]
  unfold K
  field_simp

theorem formula (x : Sources) (k : Shape.Allowed (lengthAt l a.w t) (P.move x t)) (s : ℝ) :
    P.full x t s = -(P.curvature x t s)*P.slope x t s +
      P.curvature x t 0*P.slope x t 0 + ∫ r in (0:ℝ)..s, P.inside x t r := by
  have z : P.J x t 0 = 1 :=
    (origin (w := 0) (r := 0) k.length _ (by linarith [k.length] : 0 ≤ 11*lengthAt l a.w t/20)).2.1
  rw [full,Chart.flux,P.slope_eq x k s,P.slope_eq x k 0,z,inv_one,mul_one,curvature,curvature]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun r _ => P.inside_eq x k r)

end Wing
namespace Gauge.Strip
variable (S : Strip a η C)

theorem inside_cont (hx : S.In x) : Continuous (Function.uncurry (S.P.inside x)) :=
  ((Gauge.jacobian a S.weight S.cost).cont S x hx).mul
    (((S.slope_cont hx).pow 2).add
      ((continuous_const.sub ((S.curvature_cont hx).pow 4)).div_const _))

theorem flux_cont (hx : S.In x) : Continuous (Function.uncurry (S.P.full x)) := by
  have f := S.curvature_cont hx
  have g := S.slope_cont hx
  have e := ((f.neg.mul g).add (((f.uncurry_right 0).mul (g.uncurry_right 0)).comp
    (continuous_fst (Y := ℝ)))).add (moving_integral (S.inside_cont hx))
  exact e.congr fun y => (S.P.formula x ⟨S.length y.1,S.move hx y.1⟩ y.2).symm

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.formula
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.flux_cont
