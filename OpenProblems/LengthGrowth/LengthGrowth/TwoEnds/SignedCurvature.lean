import LengthGrowth.TwoEnds.ChartMotion

/-! # The oriented continuous curvature and its intrinsic slope on each arm -/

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

def curvature (x : Sources) (t s : ℝ) :=
  truncated a (lengthAt l a.w t) s + P.low x 0 t s

def slope (x : Sources) (t s : ℝ) :=
  deriv (truncated a (lengthAt l a.w t)) s + P.invJ x t s * P.low x 1 t s

theorem derivative_curvature (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2)
    (hs : s ∈ Icc 0 (lengthAt l a.w t)) :
    HasDerivWithinAt (P.curvature x t)
      (jac (lengthAt l a.w t) (P.move x t) s * P.slope x t s)
      (Icc 0 (lengthAt l a.w t)) s := by
  have p := hl.trans (length_min hw l t)
  have j := ((truncated_smooth a (lengthAt l a.w t)).differentiable (by simp) s).hasDerivAt
  apply (j.hasDerivWithinAt.add (P.derivative hl hw x ht hs)).congr_deriv
  have r := (show (0:ℝ) < 1/2 by norm_num).trans_le (Chart.positive p hb s)
  rw [slope,invJ,mul_add,← mul_assoc,mul_inv_cancel₀ r.ne',one_mul]
  rcases Chart.separate a p (P.move x t) s with h|⟨_,h⟩
  · rw [jac,h,add_zero,one_mul]
  rw [h,mul_zero]

theorem slope_end (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) (ht : 0 ≤ t) :
    P.slope x t (lengthAt l a.w t) = 0 := by
  rw [slope,truncated_endpoint a (hl.trans (length_min hw _ _)),P.right hl hw _ ht,
    mul_zero,add_zero]

end Wing
namespace Gauge
namespace Strip
variable (S : Strip a η C)

theorem curvature_cont (hx : S.In x) :
    Continuous (Function.uncurry (S.P.curvature x)) :=
  (profile S.front S.cost η).cont S x hx

theorem slope_cont (hx : S.In x) :
    Continuous (Function.uncurry (S.P.slope x)) :=
  ((Gauge.slope S.front η C).cont S x hx).add
    (((reciprocal a S.weight S.cost).cont S x hx).mul (S.P.low_joint x 1))

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.derivative_curvature
#print axioms LengthGrowth.TwoEnds.Motion.Wing.slope_end
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.slope_cont
