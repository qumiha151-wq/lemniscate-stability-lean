import Migration.HalfRhs

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem term_bound {r v w j U : ℝ} (rp : 0 < r) (hv : |v| ≤ 2*r)
    (hw : |w| ≤ 2*r^2) (hj : |j| ≤ 12*r^3) (hu : |U| ≤ 21*r^3) (z z₁ z₂ : ℝ) :
    |sourceTerms v w j U z z₁ z₂| ≤ 10*r^2*|z₂| + 41*r^3*|z₁| + 132*r^4*|z| := by
  have top : |-(5/2)*v^2| ≤ 10*r^2 := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<5/2),abs_pow]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hv 2]
  have mid : |U-5*v*w| ≤ 41*r^3 := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith only [hu,mul_le_mul hv hw (abs_nonneg _) (by positivity)]
  have low : |3*w^2+4*v*j+(3/2)*v^4| ≤ 132*r^4 := by
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hw 2,
      mul_le_mul hv hj (abs_nonneg _) (by positivity),pow_le_pow_left₀ (abs_nonneg _) hv 4]
  unfold sourceTerms
  apply (abs_sub ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul,abs_mul (U-5*v*w),abs_mul (3*w^2+4*v*j+(3/2)*v^4)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right top (abs_nonneg _))
    (mul_le_mul_of_nonneg_right mid (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right low (abs_nonneg _))

structure Coefficients (r : ℝ) (f : ℝ → ℝ) : Prop where
  v : ∀ x, |iteratedDeriv 1 f x| ≤ 2*r
  w : ∀ x, |iteratedDeriv 2 f x| ≤ 2*r^2
  j : ∀ x, |iteratedDeriv 3 f x| ≤ 12*r^3
  U : ∀ x, |scalarU f x| ≤ 21*r^3

theorem Coefficients.dominated {r : ℝ} {f : ℝ → ℝ} (t : Coefficients r f) (rp : 0 < r)
    (z : ℝ → ℝ) : Dominated r z (lower f z) :=
  fun x => term_bound rp (t.v x) (t.w x) (t.j x) (t.U x) _ _ _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.term_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.Coefficients.dominated
