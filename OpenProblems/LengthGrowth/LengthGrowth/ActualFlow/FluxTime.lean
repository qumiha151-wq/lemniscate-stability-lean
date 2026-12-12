import LengthGrowth.ActualFlow.LoopInitial
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating a pointwise time increment across the fixed unit chart.
Integrability at the terminal time follows from the evolution itself. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {T : ℝ} (hT : 0 ≤ T) {p r : ℝ → ℝ → ℝ}
  (h0 : IntervalIntegrable (p 0) volume 0 1)
  (hi : Integrable (Function.uncurry r)
    ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 1))))
  (he : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
    p T x - p 0 x = ∫ t in (0:ℝ)..T, r t x)

include hT h0 hi he

theorem time_end_integrable : IntervalIntegrable (p T) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h0
  refine (hi.integral_prod_right.add h).congr ?_
  filter_upwards [he] with x hx
  rw [intervalIntegral.integral_of_le hT] at hx
  exact (sub_eq_iff_eq_add.mp hx).symm

theorem time_integral :
    (∫ x in (0:ℝ)..1, p T x) - (∫ x in (0:ℝ)..1, p 0 x) =
      ∫ t in (0:ℝ)..T, (∫ x in (0:ℝ)..1, r t x) := by
  rw [← intervalIntegral.integral_sub (time_end_integrable hT h0 hi he) h0,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hT]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact hx.trans (intervalIntegral.integral_of_le hT)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.time_integral
