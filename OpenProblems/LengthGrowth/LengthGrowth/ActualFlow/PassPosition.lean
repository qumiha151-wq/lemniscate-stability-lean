import LengthGrowth.ActualFlow.ArcExpand

/-! Change of spatial coordinate in the closing condition.
The length multiplier inside the cosine comes from the accumulated
phase, and the outer multiplier from the position integral. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem pass_phase (R : ℝ) (k : ℝ → ℝ) (z : ℝ) :
    phase R k (R*z) = R * ∫ y in z..1, k (R*y) := by
  simpa only [phase,smul_eq_mul,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := z) (b := 1) k R).symm

theorem pass_position_eq (R : ℝ) (k : ℝ → ℝ) :
    position R k = R * ∫ z in (0:ℝ)..1, Real.cos (R * ∫ y in z..1, k (R*y)) := by
  simpa only [position,smul_eq_mul,mul_zero,mul_one,pass_phase] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun x => Real.cos (phase R k x)) R).symm

theorem pass_position {R : ℝ} {k : ℝ → ℝ} (hR : 1 ≤ R) (hk : position R k = 0) :
    (∫ z in (0:ℝ)..1, Real.cos (R * ∫ y in z..1, k (R*y))) = 0 := by
  rw [pass_position_eq] at hk
  exact (mul_eq_zero.mp hk).resolve_left (zero_lt_one.trans_le hR).ne'

/-- The fixed initial data can be specified through any representative
that agrees with the rescaled curvature almost everywhere. -/
theorem pass_position_ae {R : ℝ} {k W : ℝ → ℝ} (hR : 1 ≤ R) (hk : position R k = 0)
    (hW : ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) 1), W y = k (R*y)) :
    (∫ z in (0:ℝ)..1, Real.cos (R * ∫ y in z..1, W y)) = 0 := by
  refine Eq.trans ?_ (pass_position hR hk)
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  have he : (∫ y in z..1, W y) = ∫ y in z..1, k (R*y) := by
    rw [intervalIntegral.integral_of_le hz.2,intervalIntegral.integral_of_le hz.2]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hz.1) le_rfl) hW)
  simp only [he]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_phase
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_position_eq
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_position
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_position_ae
