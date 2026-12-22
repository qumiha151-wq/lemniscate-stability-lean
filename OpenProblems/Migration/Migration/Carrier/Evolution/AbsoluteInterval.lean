import Migration.Carrier.Evolution.TimeGain

/-! # Bound oriented integrals for both endpoint choices by the same exponential comparison -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution

variable {a b : ℝ}

theorem oriented_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ}
    (h : ∀ s ∈ uIcc a b, ‖f s‖ ≤ g s) (c : Continuous g) :
    ‖∫ s in a..b, f s‖ ≤ |∫ s in a..b, g s| := by
  rcases le_total a b with v | v
  · rw [uIcc_of_le v] at h
    exact (intervalIntegral.norm_integral_le_of_norm_le v
      (Filter.Eventually.of_forall fun s j => h s (Ioc_subset_Icc_self j))
      (c.intervalIntegrable ..)).trans (le_abs_self _)
  rw [uIcc_of_ge v] at h
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (f := g),
    norm_neg,abs_neg]
  exact (intervalIntegral.norm_integral_le_of_norm_le v
    (Filter.Eventually.of_forall fun s j => h s (Ioc_subset_Icc_self j))
    (c.intervalIntegrable ..)).trans (le_abs_self _)

variable {d ν t M : ℝ} {f : ℝ → ℂ}

theorem control_bound (d ν : ℝ) (h : ∀ s ∈ Icc a b, ‖f s‖ ≤ M)
    (w : t ∈ Icc a b) :
    |control d ν a b f t| ≤ |∫ s in start ν a b..t, fade d ν t s| * M := by
  have p := (norm_nonneg _).trans (h t w)
  have k (s) (v : s ∈ uIcc (start ν a b) t) :
      ‖fade d ν t s * ‖f s‖‖ ≤ fade d ν t s * M := by
    have r := (fade_pos d ν t s).le
    rw [Real.norm_of_nonneg (mul_nonneg r (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (h s (forward w v).1) r
  have y := oriented_bound k (show Continuous (fun s => fade d ν t s*M)
    from (fade_left ..).mul continuous_const)
  rwa [intervalIntegral.integral_mul_const,abs_mul,abs_of_nonneg p,Real.norm_eq_abs] at y

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.oriented_bound
#print axioms MigrationGeometry.Carrier.Evolution.control_bound
