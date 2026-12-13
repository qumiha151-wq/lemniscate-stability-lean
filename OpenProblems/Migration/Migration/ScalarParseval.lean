import Migration.ScalarIntegrals
import Migration.FactorParseval

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes
set_option maxHeartbeats 800000

theorem spectral_first {q : ℝ → ℝ} (S : Finset ℤ) (c : ℤ → ℂ) (a : ℝ)
    (rep : ∀ x, q x = a + 2*(factor S c x).re) :
    iteratedDeriv 1 q = fun x => 2*(factor S (fun k => (k:ℂ)*Complex.I*c k) x).re := by
  funext x
  have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (factor_deriv S c x)).const_mul (2:ℝ)).const_add a
  rw [iteratedDeriv_one,funext rep]
  exact h.deriv

theorem spectral_deriv_mass (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in (0:ℝ)..period, factorSquare S (fun k => (k:ℂ)*Complex.I*c k) x) =
      period * ∑ k ∈ S, ((k:ℝ)*‖c k‖)^2 := by
  rw [factorSquare_integral]
  simp only [norm_mul,Complex.norm_intCast,Complex.norm_I,mul_one,mul_pow,sq_abs]

/-- The real projection estimate does not require one-sided frequencies. -/
theorem spectral_energy {q : ℝ → ℝ} (S : Finset ℤ) (c : ℤ → ℂ) (a : ℝ)
    (rep : ∀ x, q x = a + 2*(factor S c x).re) :
    jetEn 1 q ≤ 4*period * ∑ k ∈ S, ((k:ℝ)*‖c k‖)^2 := by
  let d := fun k : ℤ => (k:ℂ)*Complex.I*c k
  have cs : Continuous (factorSquare S d) := (factor_cont S d).norm.pow 2
  have cr : Continuous (fun x => (2*(factor S d x).re)^2) :=
    ((Complex.continuous_re.comp (factor_cont S d)).const_mul 2).pow 2
  rw [jetEn,spectral_first S c a rep]
  calc
    _ ≤ ∫ x in (0:ℝ)..period, 4*factorSquare S d x := by
      apply intervalIntegral.integral_mono_on period_pos.le (cr.intervalIntegrable ..)
        ((cs.const_mul 4).intervalIntegrable ..)
      intro x _
      change (2*(factor S d x).re)^2 ≤ 4*‖factor S d x‖^2
      have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (factor S d x)) 2
      rw [sq_abs] at h
      linarith only [h]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,spectral_deriv_mass S c,← mul_assoc (4:ℝ) period]

/-- Positive frequencies have no zero frequency in the complex square. -/
theorem spectral_zero_square (S : Finset ℤ) (d : ℤ → ℂ) (pos : ∀ k ∈ S, 0 < k) :
    (∫ x in (0:ℝ)..period, (factor S d x * factor S d x).re) = 0 := by
  let U := (S ×ˢ S).image fun z => z.1 + z.2
  have closed (k : ℤ) (hk : k ∈ S) (l : ℤ) (hl : l ∈ S) : k+l ∈ U :=
    Finset.mem_image.mpr ⟨(k,l),Finset.mem_product.mpr ⟨hk,hl⟩,rfl⟩
  have nz : (0:ℤ) ∉ U := by
    intro h
    obtain ⟨⟨k,l⟩,p,e⟩ := Finset.mem_image.mp h
    obtain ⟨hk,hl⟩ := Finset.mem_product.mp p
    exact (add_pos (pos k hk) (pos l hl)).ne' e
  have c : Continuous (fun x => factor S d x * factor S d x) :=
    (factor_cont S d).mul (factor_cont S d)
  have h := Complex.reCLM.intervalIntegral_comp_comm (a:=0) (b:=period) (μ:=volume)
    (c.intervalIntegrable ..)
  simp only [factor_mul S S U d d closed,factor_integral,if_neg nz,mul_zero,map_zero] at h
  simp_rw [factor_mul S S U d d closed]
  exact h

/-- For a real trigonometric polynomial specified by its positive
frequencies the factor is exactly two, with no constant-mode term. -/
theorem spectral_energy_exact {q : ℝ → ℝ} (S : Finset ℤ) (c : ℤ → ℂ) (a : ℝ)
    (rep : ∀ x, q x = a + 2*(factor S c x).re) (pos : ∀ k ∈ S, 0 < k) :
    jetEn 1 q = 2*period * ∑ k ∈ S, ((k:ℝ)*‖c k‖)^2 := by
  let d := fun k : ℤ => (k:ℂ)*Complex.I*c k
  have cs : Continuous (factorSquare S d) := (factor_cont S d).norm.pow 2
  have cz : Continuous (fun x => (factor S d x * factor S d x).re) :=
    Complex.continuous_re.comp ((factor_cont S d).mul (factor_cont S d))
  rw [jetEn,spectral_first S c a rep]
  calc
    _ = ∫ x in (0:ℝ)..period, 2*(factorSquare S d x + (factor S d x * factor S d x).re) := by
      apply intervalIntegral.integral_congr
      intro x _
      change (2*(factor S d x).re)^2 = 2*(‖factor S d x‖^2 + (factor S d x * factor S d x).re)
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (cs.intervalIntegrable ..) (cz.intervalIntegrable ..),
        spectral_zero_square S d pos,add_zero,spectral_deriv_mass S c,← mul_assoc (2:ℝ) period]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.spectral_first
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.spectral_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.spectral_energy_exact

