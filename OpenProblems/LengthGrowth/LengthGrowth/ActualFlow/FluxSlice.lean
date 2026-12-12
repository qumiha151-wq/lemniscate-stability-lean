import LengthGrowth.ActualFlow.LoopInitial

/-! The spatial flux identity at one time. Absolute continuity of the three
primitive fields suffices, with the differential equations imposed almost everywhere. -/

noncomputable section
open MeasureTheory Set Real
namespace LengthGrowth.RotatingFront.Rows.Join

private def flux (θ B F : ℝ → ℝ) (x : ℝ) : ℝ :=
  B x * cos (θ x) + F x * sin (θ x)

variable {l d : ℝ} {θ B F v h : ℝ → ℝ}
  (hθ : AbsolutelyContinuousOnInterval θ 0 1)
  (hB : AbsolutelyContinuousOnInterval B 0 1)
  (hF : AbsolutelyContinuousOnInterval F 0 1)
  (eq : ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt θ (l*v x) x ∧
    HasDerivAt B (l/2+d-l*v x*F x) x ∧
    HasDerivAt F (l*(v x*B x-h x)) x)

include hθ hB hF in
private theorem flux_ac : AbsolutelyContinuousOnInterval (flux θ B F) 0 1 :=
  (hB.mul (ac_contraction hθ cos abs_cos_sub_cos_le)).add
    (hF.mul (ac_contraction hθ sin abs_sin_sub_sin_le))

include eq in
private theorem flux_deriv :
    deriv (flux θ B F) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)]
      fun x => (l/2+d)*cos (θ x) - l*h x*sin (θ x) := by
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set (μ := volume)
    (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := 1))]
  filter_upwards [ae_restrict_of_ae eq, ae_restrict_mem measurableSet_Ioo] with x he hx
  obtain ⟨ha,hb,hf⟩ := he hx
  have e : HasDerivAt (flux θ B F) ((l/2+d)*cos (θ x) - l*h x*sin (θ x)) x := by
    refine ((hb.mul ha.cos).add (hf.mul ha.sin)).congr_deriv ?_
    ring
  exact e.deriv

include hθ hB hF eq

theorem flux_integrable :
    IntervalIntegrable (fun x => (l/2+d)*cos (θ x) - l*h x*sin (θ x)) volume 0 1 :=
  (flux_ac hθ hB hF).intervalIntegrable_deriv.congr_ae (flux_deriv eq)

theorem flux_difference :
    (∫ x in (0:ℝ)..1, (l/2+d)*cos (θ x) - l*h x*sin (θ x)) =
      B 1 * cos (θ 1) + F 1 * sin (θ 1) - (B 0 * cos (θ 0) + F 0 * sin (θ 0)) := by
  rw [← intervalIntegral.integral_congr_ae_restrict (flux_deriv eq)]
  exact (flux_ac hθ hB hF).integral_deriv_eq_sub

theorem flux_slice (b0 : B 0 = 0) (b1 : B 1 = 0) (f0 : F 0 = 0) (a1 : θ 1 = 0) :
    (∫ x in (0:ℝ)..1, (l/2+d)*cos (θ x) - l*h x*sin (θ x)) = 0 := by
  rw [flux_difference hθ hB hF eq, b0, b1, f0, a1]
  simp

#print axioms flux_integrable
#print axioms flux_difference
#print axioms flux_slice

end LengthGrowth.RotatingFront.Rows.Join
