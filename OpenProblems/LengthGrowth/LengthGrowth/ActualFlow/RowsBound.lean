import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows

/-- The weight never exceeds its initial envelope, so its action on
arbitrary L² representatives costs at most the same constant. -/
theorem weight_estimate {b : ℝ → ℝ} {C : ℝ}
    (hb : ∀ s : ℝ, 0 ≤ s → |b s| ≤ C * Real.exp (-(1/8)*s)) (f g : H)
    (h : ⇑g =ᵐ[half] fun s => (b s : ℂ) * f s) : ‖g‖ ≤ C * ‖f‖ := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0 le_rfl)
  have hp : ∀ᵐ s ∂half, 0 < s := ae_restrict_mem measurableSet_Ioi
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,hp] with s hs pos
  rw [hs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (hb s pos.le).trans (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) pos.le)))

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.weight_estimate
