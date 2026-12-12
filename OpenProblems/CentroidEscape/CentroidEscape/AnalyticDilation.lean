import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Scaling an arclength centroid in a fixed scalar direction. -/

noncomputable section
open Filter MeasureTheory
namespace CentroidEscape.Analytic

/-- A dilation by a positive factor scales both the coordinate and the
arclength density. One copy of the factor cancels with the new length. -/
theorem dilation_identity {L r : ℝ} {y : ℝ → ℝ} (hl : 0 < L)
    (hi : IntervalIntegrable y volume 0 L) (hr : 0 < r) :
    IntervalIntegrable (fun s => (r * y s) * r) volume 0 L ∧
    (∫ s in 0..L, (r * y s) * r) / (∫ _s in 0..L, r) = r * ((∫ s in 0..L, y s) / L) := by
  refine ⟨(hi.const_mul r).mul_const r,?_⟩
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

/-- A positive scalar coordinate of the initial centroid diverges under
the fourth-root dilation, with the denominator evaluated on the dilated arc. -/
theorem dilation_escape {L : ℝ} {y : ℝ → ℝ} (hl : 0 < L)
    (hi : IntervalIntegrable y volume 0 L) (hp : 0 < (∫ s in 0..L, y s) / L) :
    Tendsto (fun t : ℝ =>
      (∫ s in 0..L, ((1 + 4*t) ^ (1/4 : ℝ) * y s) * (1 + 4*t) ^ (1/4 : ℝ)) /
      (∫ _s in 0..L, (1 + 4*t) ^ (1/4 : ℝ))) atTop atTop := by
  have clock : Tendsto (fun t : ℝ => 1 + 4*t) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop (R/4)] with t ht
    linarith only [ht]
  have scale : Tendsto (fun t : ℝ => (1 + 4*t) ^ (1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp clock
  apply (scale.atTop_mul_const hp).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (dilation_identity hl hi
    (by positivity : 0 < (1 + 4*t) ^ (1/4 : ℝ))).2.symm

end CentroidEscape.Analytic
#print axioms CentroidEscape.Analytic.dilation_identity
#print axioms CentroidEscape.Analytic.dilation_escape
