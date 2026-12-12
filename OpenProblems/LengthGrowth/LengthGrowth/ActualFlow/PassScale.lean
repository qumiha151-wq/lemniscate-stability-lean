import LengthGrowth.ActualFlow.ScaleEndIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Spatial rescaling from the moving interval to the unit interval.
The exact measure identity lets us transport arbitrary null sets.
The norm comparison is valid even without a measurability assumption. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {L : ℝ}

theorem pass_scale_map (hL : 0 < L) :
    Measure.map (fun z => L*z) (endMeasure 1) = ENNReal.ofReal |L⁻¹| • endMeasure L := by
  have h : (fun z => L*z) ⁻¹' Ioc 0 L = Ioc (0:ℝ) 1 := by
    ext z
    simp only [mem_preimage,mem_Ioc]
    constructor
    · intro hz
      exact ⟨pos_of_mul_pos_right hz.1 hL.le,
        (mul_le_mul_iff_right₀ hL).mp (by rw [mul_one]; exact hz.2)⟩
    intro hz
    exact ⟨mul_pos hL hz.1,(mul_le_mul_of_nonneg_left hz.2 hL.le).trans_eq (mul_one L)⟩
  unfold endMeasure
  rw [← h, ← Measure.restrict_map (f := fun z : ℝ => L*z) (measurable_const.mul measurable_id) measurableSet_Ioc,
    Real.map_volume_mul_left hL.ne', Measure.restrict_smul]

theorem pass_scale_ae (hL : 1 ≤ L) {p : ℝ → Prop}
    (h : ∀ᵐ x ∂endMeasure L, p x) : ∀ᵐ z ∂endMeasure 1, p (L*z) := by
  have hm : Measurable (fun z : ℝ => L*z) := measurable_const.mul measurable_id
  apply ae_of_ae_map hm.aemeasurable
  rw [pass_scale_map (zero_lt_one.trans_le hL)]
  exact Measure.ae_smul_measure h _

theorem pass_scale_mem (hL : 1 ≤ L) {f : ℝ → ℝ} (hf : MemLp f 2 (endMeasure L)) :
    MemLp (fun z => f (L*z)) 2 (endMeasure 1) := by
  have hm : Measurable (fun z : ℝ => L*z) := measurable_const.mul measurable_id
  apply MemLp.comp_of_map (g := f) _ hm.aemeasurable
  rw [pass_scale_map (zero_lt_one.trans_le hL)]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem pass_scale_square (hL : 0 < L) (f : ℝ → ℝ) :
    L * (∫ z in Ioc (0:ℝ) 1, (f (L*z))^2) = ∫ x in Ioc (0:ℝ) L, (f x)^2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hL.le]
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun x => (f x)^2) L)

theorem pass_scale_norm (hL : 1 ≤ L) (f : ℝ → ℝ) :
    endNorm 1 (fun z => f (L*z)) ≤ endNorm L f := by
  apply Real.sqrt_le_sqrt
  exact (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) hL).trans_eq
    (pass_scale_square (zero_lt_one.trans_le hL) f)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_map
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_mem
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_square
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_norm
