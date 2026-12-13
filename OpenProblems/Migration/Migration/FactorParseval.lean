import Migration.FactorConvolution

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem factor_coeff (s : Finset ℤ) (q : ℤ → ℂ) (n : ℤ) :
    coeff (factor s q) n = if n ∈ s then q n else 0 := by
  change fourierCoeffOn Field.period_pos (fun x => ∑ k ∈ s, q k * Field.wave k x) n = _
  trans ∑ k ∈ s, fourierCoeffOn Field.period_pos (fun x => q k * Field.wave k x) n
  · simp only [Field.coeff_integral,Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (f := fun k x =>
      Field.wave (-n) x * (q k * Field.wave k x)),Finset.smul_sum]
    intro k _
    exact (show Continuous (fun x => Field.wave (-n) x * (q k * Field.wave k x)) by
      unfold Field.wave; fun_prop).intervalIntegrable ..
  · have term (k : ℤ) :
        fourierCoeffOn Field.period_pos (fun x => q k * Field.wave k x) n =
          if n = k then q k else 0 := by
      rw [fourierCoeffOn.const_mul,Field.coeff_wave]
      by_cases e : n = k <;> simp [e]
    simp only [term,Finset.sum_ite_eq]

theorem factor_integral (s : Finset ℤ) (q : ℤ → ℂ) :
    (∫ x in (0:ℝ)..period, factor s q x) = (period:ℂ) * (if 0 ∈ s then q 0 else 0) := by
  have z := factor_coeff s q 0
  change fourierCoeffOn Field.period_pos (factor s q) 0 = _ at z
  have w (x : ℝ) : Field.wave (-0) x = 1 := by simp [Field.wave]
  rw [Field.coeff_integral] at z
  simp only [w,one_mul,one_div,Complex.real_smul,Complex.ofReal_inv] at z
  rw [← z,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr period_pos.ne')]

theorem diagCoeff_zero (s : Finset ℤ) (q : ℤ → ℂ) :
    (diagCoeff s s q q 0).re = ∑ k ∈ s, ‖q k‖^2 := by
  rw [diagCoeff,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [sub_zero,if_pos hk,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- Exact integral of the squared modulus with unnormalized Lebesgue measure. -/
theorem factorSquare_integral (s : Finset ℤ) (q : ℤ → ℂ) :
    (∫ x in (0:ℝ)..period, factorSquare s q x) = period * ∑ k ∈ s, ‖q k‖^2 := by
  let u : Finset ℤ := insert 0 ((s ×ˢ s).image fun z => z.1 - z.2)
  have hu : 0 ∈ u := Finset.mem_insert_self ..
  have closed (k : ℤ) (hk : k ∈ s) (l : ℤ) (hl : l ∈ s) : k-l ∈ u :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k,l),Finset.mem_product.mpr ⟨hk,hl⟩,rfl⟩)
  simp_rw [factorSquare_diag s u q closed]
  have e := Complex.reCLM.intervalIntegral_comp_comm (a := 0) (b := period)
    (μ := volume) ((factor_cont u (diagCoeff s s q q)).intervalIntegrable ..)
  simp only [Complex.reCLM_apply,factor_integral,if_pos hu,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,diagCoeff_zero] at e
  exact e

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_coeff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.diagCoeff_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_integral
