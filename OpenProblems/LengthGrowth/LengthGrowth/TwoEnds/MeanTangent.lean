import LengthGrowth.TwoEnds.HorizontalClose

/-! # Both components of the period integral of the tangent vanish -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {u : ℝ → ℝ} {d : ℝ}


theorem return_integral {r : ℝ} {φ F : ℝ → ℝ}
    (v : ∀ x ∈ Icc (2:ℝ) 4, φ x = -φ (4-x)) :
    (∫ x in (2:ℝ)..4, r*F (φ x)) = ∫ x in (0:ℝ)..2, r*F (-φ x) := by
  let G := fun x => r*F (-φ x)
  have e : EqOn (fun x => r*F (φ x)) (fun x => G (4-x)) (uIcc (2:ℝ) 4) := by
    rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)]
    intro x i
    exact congrArg (fun z => r*F z) (v x i)
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_comp_sub_left,sub_self,
    show (4:ℝ)-2=2 by norm_num]

theorem Matched.mean_tangent (e : Matched n M L k) (c : Continuous k)
    (t : Continuous (doubled M L k)) :
    (∫ x in (0:ℝ)..4, rate M L*cos (azimuth M L k x)) = 0 ∧
    (∫ x in (0:ℝ)..4, rate M L*sin (azimuth M L k x)) = 0 := by
  have a : Continuous (azimuth M L k) :=
    continuous_iff_continuousAt.mpr fun x => (azimuth_d t x).continuousAt
  have i : Continuous (fun x => rate M L*cos (azimuth M L k x)) :=
    continuous_const.mul (continuous_cos.comp a)
  have j : Continuous (fun x => rate M L*sin (azimuth M L k x)) :=
    continuous_const.mul (continuous_sin.comp a)
  have b (x) (h : x ∈ Icc (2:ℝ) 4) : azimuth M L k x = -azimuth M L k (4-x) :=
    azimuth_right h
  rw [← intervalIntegral.integral_add_adjacent_intervals (i.intervalIntegrable 0 2)
    (i.intervalIntegrable 2 4),← intervalIntegral.integral_add_adjacent_intervals
    (j.intervalIntegrable 0 2) (j.intervalIntegrable 2 4),
    return_integral (F:=cos) b,return_integral (F:=sin) b]
  simp only [cos_neg,sin_neg,mul_neg,intervalIntegral.integral_neg,e.cos_mean c,add_neg_cancel,
    zero_add,and_self]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Matched.mean_tangent
