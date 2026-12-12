import Migration.QuarterPhysicalResidual

/-! One encoded unit controls the angle, first spatial derivative, and
second spatial derivative with gains 1, K and K² respectively. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field Quarter
variable {h K : ℝ}
set_option maxHeartbeats 800000

private theorem norm_gain (hk : 1≤K) (x y : Spectrum h) (G : ℝ)
    (cap : ∀ n, ‖y n‖ ≤ G * factor K n * ‖x n‖) :
    ‖y‖ ≤ G*‖encode hk x‖ := by
  rw [←abs_total,←abs_total (encode hk x),←tsum_mul_left]
  apply (abs_summable y).tsum_le_tsum _ ((abs_summable _).mul_left _)
  intro n
  rw [encode_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos K n),←mul_assoc]
  exact cap n

theorem angle_gain (hk : 1≤K) (x : Spectrum h) :
    ‖angleSpectrum x‖ ≤ ‖encode hk x‖ := by
  rw [←one_mul ‖encode hk x‖]
  apply norm_gain
  intro n
  change ‖plainSymbol n • x n‖ ≤ _
  rw [norm_smul,one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [plainSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (le_max_left ..) (by positivity)

theorem tangent_gain (hk : 1≤K) (x : Spectrum h) :
    ‖tangentRate x‖ ≤ K*‖encode hk x‖ := by
  apply norm_gain
  intro n
  change ‖firstSymbol n • x n‖ ≤ _
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [firstSymbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos (by positivity : (0:ℝ)<1+(n:ℝ)^2),factor,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases low : |(n:ℝ)|≤K
  · exact low.trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · have pos : 0<K := by positivity
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge low) (abs_nonneg (n:ℝ))
    rw [←sq,sq_abs] at b
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) pos.le)
    field_simp
    nlinarith only [b]

theorem second_gain (hk : 1≤K) (x : Spectrum h) :
    ‖secondRate x‖ ≤ K^2*‖encode hk x‖ := by
  apply norm_gain
  intro n
  change ‖secondSymbol n • x n‖ ≤ _
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [secondSymbol,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity),factor,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)

end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.tangent_gain
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.second_gain
