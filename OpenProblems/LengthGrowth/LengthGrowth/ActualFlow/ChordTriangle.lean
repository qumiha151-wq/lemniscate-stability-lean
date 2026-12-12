import LengthGrowth.ActualFlow.ArcRemainder
import LengthGrowth.ActualFlow.ChordScalar

/-! Pair the two complementary triangles to retain the factor one half
in the symmetric chord estimate. -/

noncomputable section
open MeasureTheory Set Real
namespace LengthGrowth.RotatingFront.Rows.Join

theorem triangle_product {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    (∫ x in (0:ℝ)..R, (f x * phase R g x + g x * phase R f x)) =
      (∫ x in (0:ℝ)..R, f x) * (∫ x in (0:ℝ)..R, g x) := by
  have h₁ := hf.mul_continuousOn (phase_continuous hg)
  have h₂ := hg.mul_continuousOn (phase_continuous hf)
  have h₃ := hg.continuousOn_mul
    (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc)
  rw [intervalIntegral.integral_add h₁ h₂,phase_triangle (zero_le_one.trans hR) hg hf,
    ← intervalIntegral.integral_add h₃ h₂,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hs := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have ht := hf.mono_set (uIcc_subset_uIcc hx right_mem_uIcc)
  dsimp only
  rw [mul_comm (g x),← add_mul,phase,intervalIntegral.integral_add_adjacent_intervals hs ht]

theorem chord_half {a b c d u v X Y Z B : ℝ}
    (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2)
    (hc : |c| ≤ X) (hd : |d| ≤ Y) (he : |c-d| ≤ Z) :
    |(a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1)))| ≤
        B/2 * (|u-v| * (X+Y) + (|u|+|v|)*Z) := by
  have h := chord_euclidean_min (u := u) (v := v) hB hab hc hd he
  linarith only [h.trans (min_le_left _ _),h.trans (min_le_right _ _)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.triangle_product
#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_half
