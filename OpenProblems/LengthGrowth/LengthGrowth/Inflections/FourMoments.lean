import LengthGrowth.Inflections.BendingOffset
import LengthGrowth.Winding.Physical

/-! # Exact integral of the squared curvature over the four reflected copies -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

theorem four_integral {f : ℝ → ℝ} (v : f 0 = 0) (c : Continuous (arcReflect f)) :
    (∫ z in (0:ℝ)..4, (arcReflect f z)^2) = 4 * ∫ z in (0:ℝ)..1, (f z)^2 := by
  let F (s : ℝ) := (arcReflect f s)^2
  have k : Continuous F := c.pow 2
  have e : (∫ z in (0:ℝ)..1, F z) = ∫ z in (0:ℝ)..1, (f z)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro z hz
    simp [F,arcReflect_eq _ hz]
  have j : (∫ z in (0:ℝ)..1, F z) = ∫ z in (1:ℝ)..2, F z := by
    have w (x : ℝ) : F (2-x) = F x := by simp [F,arcReflect_one v]
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) F 2
    simpa only [w,sub_zero,show (2:ℝ)-1=1 by norm_num] using h
  have i : Function.Periodic F 2 := by
    intro s
    simp [F,arcReflect_two]
  have u : (∫ z in (2:ℝ)..4, F z) = ∫ z in (0:ℝ)..2, F z := by
    simpa only [show (2:ℝ)+2=4 by norm_num,zero_add] using i.intervalIntegral_add_eq 2 0
  change (∫ z in (0:ℝ)..4, F z) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 2)
    (k.intervalIntegrable _ 4),u,
    ← intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable 0 1)
      (k.intervalIntegrable _ 2),← j,e]
  ring

theorem substitute {f u : ℝ → ℝ} (v : Function.Periodic f 4) (c : Continuous f)
    (h : Change u) :
    (∫ x in (0:ℝ)..4, f (u x)*deriv u x) = ∫ x in (0:ℝ)..4, f x := by
  have e := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=4)
    (fun x _ => h.smooth x) h.continuous.continuousOn c
  rw [h.endpoints,v.intervalIntegral_add_eq (u 0) 0,zero_add] at e
  exact e

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.four_integral
#print axioms LengthGrowth.Inflections.substitute
