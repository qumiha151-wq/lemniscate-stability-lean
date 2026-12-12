import LengthGrowth.ActualFlow.CorrectorJoint
import LengthGrowth.ActualFlow.JoinStrong

/-! Explicit costs of the two closing columns, after triangular calibration. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def price (D M N : ℝ) := 16 * (M + (2+D)*N)

theorem price_nonneg {D M N : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ price D M N := by
  unfold price
  positivity

private theorem column_bound {R M c : ℝ} {q : Forcing} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hc : c ≤ 256) (hq : ‖q‖^2 ≤ c*M^2/R^3) :
    ‖q‖ ≤ 16*M/(R * Real.sqrt R) := by
  have hp := zero_lt_one.trans_le hR
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, mul_pow R, Real.sq_sqrt hp.le, ← pow_succ]
  refine hq.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact hc) (sq_nonneg _)

theorem price_bound {R C D M N : ℝ} {q j : Forcing}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hC : |C| ≤ 1 + D) (hq : ‖q‖^2 ≤ 200*M^2/R^3) (hj : ‖j‖^2 ≤ 32*N^2/R^3) :
    ‖Corrector.columns C q j‖ ≤ price D M N / (R * Real.sqrt R) := by
  have h₁ := column_bound hR hM (by norm_num : (200 : ℝ) ≤ 256) hq
  have h₂ := column_bound hR hN (by norm_num : (32 : ℝ) ≤ 256) hj
  have h₃ : 1 + |C| ≤ 2 + D := by linarith
  refine (Corrector.columns_norm C q j).trans
    ((add_le_add h₁ (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))).trans_eq ?_)
  unfold price
  ring

theorem center_bound {R C D : ℝ} {c : ℝ → ℝ} (hR : 1 ≤ R)
    (hb : ∀ x ∈ Icc (0:ℝ) R, |c x| ≤ D)
    (h : ∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) : |C| ≤ 1 + D := by
  have hc := h (R/2) ⟨le_rfl, by linarith⟩
  have he : C = Real.cos (R - R/2) + c (R/2) := by linarith
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (Real.abs_cos_le_one _) (hb (R/2) ⟨by linarith, by linarith⟩))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.price_nonneg
#print axioms LengthGrowth.RotatingFront.Rows.Join.price_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.center_bound

