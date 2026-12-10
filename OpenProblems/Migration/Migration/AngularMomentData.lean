import Migration.AngularMomentGain
import Migration.AngularSmoothData

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.Weighted
open PhysicalModes

theorem phase_coeff_moment (j : ℕ) (f : ℝ → ℂ) (per : Function.Periodic f period)
    (sm : ContDiff ℝ ∞ f) : Summable (fun n => weight j n*‖coeff f n‖) := by
  induction j generalizing f with
  | zero =>
    let d := phaseData f per (sm.of_le (by decide))
    have ds : Summable (fun n => ‖d n‖) := by
      simpa using (lp.memℓp d).summable (by norm_num : 0<(1:ENNReal).toReal)
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _ ds
    intro n
    simp only [weight,pow_zero,one_mul,d,phaseData_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤1+(n:ℝ)^2)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (n:ℝ)])
  | succ j ih =>
    have sdf := (contDiff_infty_iff_deriv.mp sm).2
    have dfper : Function.Periodic (deriv f) period := by
      simpa only [iteratedDeriv_one] using periodic_iterated per 1
    have normdf (n : ℤ) : ‖coeff (deriv f) n‖=|(n:ℝ)| * ‖coeff f n‖ := by
      have edge := per 0
      rw [zero_add] at edge
      rw [coeff_space n edge (fun s => (sm.differentiable (by simp) s).hasDerivAt) sdf.continuous,
        norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
    apply ((ih f per sm).add (ih (deriv f) dfper sdf)).congr
    intro n
    change weight j n*‖coeff f n‖+weight j n*‖coeff (deriv f) n‖=_
    rw [normdf,weight,weight,pow_succ]
    ring

theorem smooth_data_moments (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f)
    (j : ℕ) : Summable (fun n => weight j n*‖phaseData f per (sm.of_le (by decide)) n‖) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _
    (phase_coeff_moment (j+2) f per sm)
  intro n
  rw [phaseData_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+(n:ℝ)^2)]
  have cap : 1+(n:ℝ)^2≤(1+|(n:ℝ)|)^2 := by nlinarith [sq_abs (n:ℝ),abs_nonneg (n:ℝ)]
  calc
    _ ≤ weight j n*((1+|(n:ℝ)|)^2*‖coeff f n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap (norm_nonneg _)) (weight_nonneg ..)
    _ = _ := by rw [weight,weight,pow_add,mul_assoc]

end MigrationGeometry.RestartDuhamel.Weighted
#print axioms MigrationGeometry.RestartDuhamel.Weighted.smooth_data_moments
