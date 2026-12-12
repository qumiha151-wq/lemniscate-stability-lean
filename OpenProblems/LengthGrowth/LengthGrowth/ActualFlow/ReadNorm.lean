import LengthGrowth.ActualFlow.ReadSobolev
import LengthGrowth.ActualFlow.ReadSegment

/-! Rescaling and subtraction of real readings of spatial L² classes. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

theorem read_scale {L : ℝ} {f : ℝ → ℝ} (c : ℝ) (hc : 0 ≤ c) :
    endNorm L (fun x => c * f x) = c * endNorm L f := by
  unfold endNorm
  simp_rw [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem read_norm_diff {L : ℝ} (f g : H) {u v : ℝ → ℝ}
    (hu : ∀ᵐ y ∂endMeasure L, u y = (f y).re)
    (hv : ∀ᵐ y ∂endMeasure L, v y = (g y).re) : endNorm L (u-v) ≤ ‖f-g‖ := by
  apply read_norm (f-g)
  have hμ : endMeasure L ≤ half :=
    Measure.restrict_mono (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  filter_upwards [hu, hv, ae_mono hμ (Lp.coeFn_sub f g)] with y hy hz he
  rw [he, Pi.sub_apply, Pi.sub_apply, Complex.sub_re, hy, hz]

theorem read_scale_add {L c : ℝ} {f g : ℝ → ℝ}
    (hc : 0 ≤ c) (hf : Continuous f) (hg : Continuous g) :
    endNorm L (fun x => c * f x + g x) ≤ c * endNorm L f + endNorm L g := by
  have hcf : MemLp (fun x => c * f x) 2 (endMeasure L) := read_mem (continuous_const.mul hf) L
  have hg' := read_mem hg L
  rw [← read_scale c hc]
  change endNorm L ((fun x => c * f x) + g) ≤ _
  rw [endNorm_lp (hcf.add hg'), MemLp.toLp_add, endNorm_lp hcf, endNorm_lp hg']
  exact norm_add_le _ _

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_scale
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_norm_diff
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_scale_add
