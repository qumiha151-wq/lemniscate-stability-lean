import Migration.BiharmonicCircle

noncomputable section
open MeasureTheory AddCircle
namespace MigrationGeometry.BiharmonicCircle

variable {P : ℝ} [hp : Fact (0<P)]

theorem coeff_sq_hasSum (f : CircleL2 P) :
    HasSum (fun n : ℤ=>‖fourierCoeff f n‖^2) (‖f‖^2) := by
  simp_rw [←fourierBasis_repr]
  have h : HasSum (fun n : ℤ=>‖fourierBasis.repr f n‖^2) (‖fourierBasis.repr f‖^2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
    simp
  simpa using h

/-- First/second spatial derivative interpolation for the actual normalized
L² functions on the circle, with derivatives specified by their Fourier modes. -/
theorem derivative_interpolation (f z₁ z₂ : CircleL2 P)
    (h₁ : ∀n : ℤ,fourierCoeff z₁ n=Complex.I*(freq P n:ℂ)*fourierCoeff f n)
    (h₂ : ∀n : ℤ,fourierCoeff z₂ n=(-(freq P n)^2:ℝ)*fourierCoeff f n) :
    ‖z₁‖^2≤‖f‖*‖z₂‖ := by
  have identity (n : ℤ) : ‖fourierCoeff z₁ n‖^2=‖fourierCoeff f n‖*‖fourierCoeff z₂ n‖ := by
    rw [h₁,h₂]
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (sq_nonneg (freq P n)),mul_pow,sq_abs]
    ring
  have hh:=lp.tsum_mul_le_mul_norm' (by simpa using Real.HolderConjugate.two_two)
    (fourierBasis.repr f) (fourierBasis.repr z₂)
  simp only [fourierBasis_repr,LinearIsometryEquiv.norm_map] at hh
  rw [←(coeff_sq_hasSum z₁).tsum_eq]
  simpa only [identity] using hh

theorem weighted_first_derivative (f z₁ z₂ : CircleL2 P)
    (h₁ : ∀n : ℤ,fourierCoeff z₁ n=Complex.I*(freq P n:ℂ)*fourierCoeff f n)
    (h₂ : ∀n : ℤ,fourierCoeff z₂ n=(-(freq P n)^2:ℝ)*fourierCoeff f n)
    {r : ℝ} (hr : 0≤r) : 2*r*‖z₁‖≤‖f‖+r^2*‖z₂‖ := by
  have h:=mul_le_mul_of_nonneg_left (derivative_interpolation f z₁ z₂ h₁ h₂) (sq_nonneg r)
  have b : (2*r*‖z₁‖)^2≤(‖f‖+r^2*‖z₂‖)^2 := by nlinarith only [h,sq_nonneg (‖f‖-r^2*‖z₂‖)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp b

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.weighted_first_derivative
