import SolitonClassification.Limits.FlatIntegrals

/-! # An affine majorant and lower bounds for the elliptic moments -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem ellipse_integral_bounds {r : ℝ} (p : r∈Icc (0:ℝ) 1) :
    4≤ovalMoment r 1 ∧ 8/3≤ovalMoment r 3 ∧
      ovalMoment r 3-8/3≤3*(ovalMoment r 1-4) := by
  have h : (0:ℝ)≤2*π := by positivity
  have j : IntervalIntegrable (ovalWeight r) volume 0 (2*π) :=
    (weight_cont r).intervalIntegrable _ _
  have k : IntervalIntegrable (fun x => |cos x|) volume 0 (2*π) :=
    (continuous_cos.abs).intervalIntegrable _ _
  have u : IntervalIntegrable (fun x => ovalWeight r x^3) volume 0 (2*π) :=
    (show Continuous (fun x => ovalWeight r x^3) from (weight_cont r).pow 3).intervalIntegrable _ _
  have v : IntervalIntegrable (fun x => |cos x|^3) volume 0 (2*π) :=
    (show Continuous (fun x => |cos x|^3) by fun_prop).intervalIntegrable _ _
  have l := intervalIntegral.integral_mono_on h k j (fun x _ => weight_lower r x)
  have m := intervalIntegral.integral_mono_on h v u
    (fun x _ => pow_le_pow_left₀ (abs_nonneg _) (weight_lower r x) 3)
  have b := intervalIntegral.integral_mono_on h (u.sub v) ((j.sub k).const_mul 3)
    (fun x _ => tangent_cubic (abs_nonneg _) (weight_lower r x) (weight_upper p x))
  rw [flat_first] at l
  rw [flat_third] at m
  rw [intervalIntegral.integral_sub u v,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub j k,flat_first,flat_third] at b
  simpa only [ovalMoment,pow_one] using And.intro l (And.intro m b)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ellipse_integral_bounds
