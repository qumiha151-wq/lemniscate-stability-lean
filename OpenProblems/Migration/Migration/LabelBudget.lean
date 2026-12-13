import Migration.LabelGeometry

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

/-- Integrate the nonnegative square root. Cauchy's inequality is obtained
by completing the square, so the zero-budget case needs no division. -/
theorem rms_budget {F : ℝ → ℝ} {S d : ℝ} (hs : 0 < S) (hd : 0 ≤ d)
    (cf : ContinuousOn F (Icc 0 S)) (nf : ∀ a ∈ Icc 0 S, 0 ≤ F a)
    (bound : S * (∫ a in (0:ℝ)..S, F a) ≤ d^2) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 S) ∧
      (∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a) ∧
      (∀ a ∈ Ioo 0 S, 0 ≤ deriv L a) ∧
      (∀ a ∈ Ioo 0 S, F a ≤ (deriv L a)^2) ∧ L S - L 0 ≤ d := by
  let u := IccExtend hs.le (fun x : Icc (0:ℝ) S => Real.sqrt (F x))
  have cu : Continuous u := continuous_IccExtend_iff.mpr
    (Real.continuous_sqrt.comp (continuousOn_iff_continuous_domRestrict.mp cf))
  have eq (a : ℝ) (ha : a ∈ Icc 0 S) : u a = Real.sqrt (F a) :=
    IccExtend_of_mem hs.le _ ha
  have sq (a : ℝ) (ha : a ∈ Icc 0 S) : (u a)^2 = F a := by
    rw [eq a ha, Real.sq_sqrt (nf a ha)]
  let L := fun x : ℝ => ∫ a in (0:ℝ)..x, u a
  have der (a : ℝ) : HasDerivAt L (u a) a :=
    intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable 0 a)
      cu.stronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt
  refine ⟨L, (continuous_iff_continuousAt.mpr (fun a => (der a).continuousAt)).continuousOn,
    fun a _ => (der a).differentiableAt, ?_, ?_, ?_⟩
  · intro a ha
    rw [(der a).deriv,eq a (Ioo_subset_Icc_self ha)]
    exact Real.sqrt_nonneg _
  · intro a ha
    rw [(der a).deriv,sq a (Ioo_subset_Icc_self ha)]
  · have i : IntervalIntegrable (fun a => S^2*F a) volume 0 S :=
      (cf.intervalIntegrable_of_Icc hs.le).const_mul _
    have h : (∫ a in (0:ℝ)..S, 2*S*(L S)*u a) ≤
        ∫ a in (0:ℝ)..S, S^2*F a + (L S)^2 := by
      refine intervalIntegral.integral_mono_on hs.le
        ((cu.const_mul _).intervalIntegrable ..) (i.add (continuous_const.intervalIntegrable ..)) ?_
      intro a ha
      rw [←sq a ha]
      linarith only [sq_nonneg (S*u a - L S)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add i (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
    change 2*S*(L S)*(L S) ≤ S^2*(∫ a in (0:ℝ)..S, F a) + S*(L S)^2 at h
    have q : (L S)^2 ≤ d^2 := by
      apply le_of_mul_le_mul_left _ hs
      linarith only [h, mul_le_mul_of_nonneg_left bound hs.le]
    rw [show L 0 = 0 by simp [L],sub_zero]
    nlinarith

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.rms_budget

