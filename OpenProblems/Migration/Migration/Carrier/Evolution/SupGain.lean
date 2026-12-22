import Migration.Carrier.Evolution.AbsoluteInterval

/-! # Integrate the exponential exactly for the uniform-in-time estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν t s M : ℝ} {f : ℝ → ℂ}

theorem fade_source_deriv (d ν t s : ℝ) :
    HasDerivAt (fade d ν t) (d*ν*fade d ν t s) s := by
  apply ((((hasDerivAt_id' s).const_sub t).const_mul ν).const_mul (-d)).exp.congr_deriv
  unfold fade
  ring

theorem fade_identity (d ν t s : ℝ) :
    d*ν*(∫ u in s..t, fade d ν t u) = 1-fade d ν t s := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => fade_source_deriv d ν t x)
      ((continuous_const.mul (fade_left d ν t)).intervalIntegrable ..)]
  simp [fade]

theorem fade_integral (p : 0 ≤ d) (h : 0 ≤ ν*(t-s)) :
    d*|ν| * |∫ u in s..t, fade d ν t u| ≤ 1 := by
  rw [← abs_of_nonneg p,← abs_mul,← abs_mul,abs_of_nonneg p,fade_identity,
    abs_of_nonneg (sub_nonneg.mpr (fade_one p h))]
  exact sub_le_self _ (fade_pos ..).le

theorem control_sup (p : 0 ≤ d) (ν : ℝ) (h : ∀ s ∈ Icc a b, ‖f s‖ ≤ M)
    (w : t ∈ Icc a b) : d*|ν| * |control d ν a b f t| ≤ M := by
  have u := (norm_nonneg _).trans (h t w)
  have j := (forward (ν := ν) w left_mem_uIcc).2
  apply (mul_le_mul_of_nonneg_left (control_bound d ν h w) (by positivity : 0 ≤ d*|ν|)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left u (fade_integral p j)

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.fade_integral
#print axioms MigrationGeometry.Carrier.Evolution.control_sup
