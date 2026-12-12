import LengthGrowth.ActualFlow.PassOutcome

/-! The continuous low spatial derivatives satisfy their primitive
identity and mixed boundary conditions at every nonnegative time. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem mode_half_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[half] g) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  have hm : volume.restrict (Ioc 0 (t+1)) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have h : f =ᵐ[volume.restrict (Icc 0 (t+1))] g := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_mono hm he
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith) h
    hf.continuousOn hg.continuousOn ⟨ht, by linarith⟩

namespace UnitFlow

variable {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem mode_ends {t : ℝ} (ht : 0 ≤ t) :
    W t 0 0 = 0 ∧ W t 1 1 = 0 := by
  constructor
  · have hc : Continuous (fun t => W t 0 0) :=
      h.weak.c₀.comp (continuous_id'.prodMk continuous_const)
    refine mode_half_cont hc (continuous_const (y := 0)) ?_ ht
    filter_upwards [h.weak.space] with r hr
    exact hr.boundary.1
  · have hc : Continuous (fun t => W t 1 1) :=
      h.weak.c₁.comp (continuous_id'.prodMk continuous_const)
    refine mode_half_cont hc (continuous_const (y := 0)) ?_ ht
    filter_upwards [h.weak.space] with r hr
    simpa only [lengthAt,zero_mul,add_zero] using hr.boundary.2.2.1

theorem mode_slope_integral {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    W t 0 z = ∫ x in (0:ℝ)..z, W t 1 x := by
  have hc : Continuous (fun t => W t 0 z) :=
    h.weak.c₀.comp (continuous_id'.prodMk continuous_const)
  have hi : Continuous (fun t => ∫ x in (0:ℝ)..z, W t 1 x) :=
    (moving_integral (f := fun t x => W t 1 x) h.weak.c₁).comp
      (continuous_id'.prodMk continuous_const)
  refine mode_half_cont hc hi ?_ ht
  filter_upwards [h.weak.space] with r hr
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := W r 0) (f' := W r 1) (a := (0:ℝ)) (b := z)
    (fun x _ => hr.d₀ x) (hr.c₁.intervalIntegrable _ _)
  rw [hr.boundary.1,sub_zero] at he
  exact he.symm

theorem mode_slope {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (W t 0) (W t 1 z) z := by
  have hc : Continuous (W t 1) := h.weak.c₁.uncurry_left t
  rw [show W t 0 = fun y => ∫ x in (0:ℝ)..y, W t 1 x from funext (h.mode_slope_integral ht)]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_ends
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_slope_integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_slope

