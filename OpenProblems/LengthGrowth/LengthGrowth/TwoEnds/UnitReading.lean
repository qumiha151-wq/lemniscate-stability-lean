import LengthGrowth.TwoEnds.InitialReading

/-! # An affine change of arclength with angle measured at the left endpoint -/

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

namespace Neumann


variable {k : ℝ → ℝ} {z : ℝ}

theorem signed_integral (l m z : ℝ) (k : ℝ → ℝ) :
    (∫ y in (0:ℝ)..z, (l+m)*k ((l+m)*y-m)) = ∫ x in -m..((l+m)*z-m), k x := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,sub_eq_add_neg,mul_zero,zero_add] using
    intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := z) k (l+m) (-m)

theorem left_angle (c : Continuous k) (m s : ℝ) :
    (∫ x in -m..s, k x) = angle k (-bend (-m) k) s := by
  rw [angle,neg_add_eq_sub,bend,bend,intervalIntegral.integral_interval_sub_left
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]

theorem left_chord (c : Continuous k) (e : Matched n m l k) :
    (∫ x in -m..l, cos (angle k (-bend (-m) k) x)) = 0 := by
  let α := -bend (-m) k
  have b : angle k α (-m) = 0 := neg_add_cancel _
  have a := ((axis_iff c n m l α 0 0).mpr e).2
  have p : Continuous (fun x => cos (angle k α x)) := Real.continuous_cos.comp (angle_cont c α)
  rw [← intervalIntegral.integral_interval_sub_left (p.intervalIntegrable 0 l)
    (p.intervalIntegrable 0 (-m)),sub_eq_zero]
  simpa [Frame.Turning.axis,Frame.Turning.dot,along,point,b] using a

theorem Data.read_angle (M : Data) (c : Continuous k) (w : M.width 0 = l+m)
    (v : ∀ u ∈ Icc (0:ℝ) 1, M.V 0 u = k ((l+m)*u-m)) (hz : z ∈ Icc (0:ℝ) 1) :
    M.angle 0 z = LengthGrowth.TwoEnds.angle k (-bend (-m) k) ((l+m)*z-m) := by
  rw [← left_angle c,← signed_integral,Data.angle,w]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hz.1] at hu
  exact congrArg ((l+m) * ·) (v u ⟨hu.1,hu.2.trans hz.2⟩)

end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.read_angle
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.left_chord
