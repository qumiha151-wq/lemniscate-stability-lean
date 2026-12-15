import Migration.MildMajorant

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget

/-- Time primitive of the order-m derivative loss for the fourth-order kernel. -/
def allowance (m : ℕ) (v : ℝ) := (4 / (4 - (m:ℝ))) * v ^ ((4 - (m:ℝ)) / 4)

private theorem gap_pos {m : ℕ} (hm : m < 4) : 0 < 4 - (m:ℝ) :=
  sub_pos.mpr (by exact_mod_cast hm)

theorem allowance_cont {m : ℕ} (hm : m < 4) : Continuous (allowance m) :=
  continuous_const.mul (continuous_id'.rpow_const (fun _ =>
    Or.inr (div_nonneg (gap_pos hm).le (by norm_num))))

theorem allowance_zero {m : ℕ} (hm : m < 4) : allowance m 0 = 0 := by
  rw [allowance, Real.zero_rpow (div_pos (gap_pos hm) (by norm_num : (0:ℝ) < 4)).ne', mul_zero]

theorem allowance_rate {m : ℕ} (hm : m < 4) {s b : ℝ} (hs : s < b) :
    HasDerivAt (fun t => -allowance m (b-t)) (1/(root (b-s))^m) s := by
  have hp := sub_pos.mpr hs
  have d := ((hasDerivAt_id' s).const_sub b).rpow_const
    (p := (4-(m:ℝ))/4) (Or.inl hp.ne')
  apply (d.const_mul (4/(4-(m:ℝ)))).neg.congr_deriv
  rw [root, ← Real.rpow_mul_natCast hp.le, one_div, ← Real.rpow_neg hp.le,
    show (4-(m:ℝ))/4 - 1 = -((1/4:ℝ)*(m:ℝ)) by ring]
  field_simp [(gap_pos hm).ne']

theorem allowance_three (v : ℝ) : allowance 3 v = 4 * root v := by
  norm_num [allowance, root]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.allowance_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.allowance_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.allowance_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.allowance_three
