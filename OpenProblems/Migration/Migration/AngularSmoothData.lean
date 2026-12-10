import Migration.RestartDuhamelFromPDE
import Migration.RestartRealOrbit

noncomputable section
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.PhysicalModes

private def constantSlab (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ 4 f) :
    SmoothSlab 1 where
  angle _ := f
  continuous := sm.continuous.comp continuous_snd
  periodic _ := per
  smooth _ := sm
  continuousFourth := (sm.continuous_iteratedDeriv 4 le_rfl).comp continuous_snd

def phaseData (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ 4 f) : Data :=
  (constantSlab f per sm).initialData one_pos

theorem phaseData_apply (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ 4 f) (n : ℤ) :
    phaseData f per sm n = (1+(n:ℝ)^2) • coeff f n := rfl

private theorem abs_coeff (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ 4 f) :
    Summable (fun n : ℤ => ‖coeff f n‖) := by
  let d := phaseData f per sm
  have ds : Summable (fun n : ℤ => ‖d n‖) := by
    simpa using (lp.memℓp d).summable (by norm_num : 0<(1:ENNReal).toReal)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ds
  intro n
  rw [show d n=(1+(n:ℝ)^2) • coeff f n from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (n:ℝ)])

/-- Ordinary smooth periodic initial angles supply the fourth Fourier moment
required by the strong-solution construction. -/
theorem phaseData_fourth (f : ℝ → ℂ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f) :
    Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖phaseData f per (sm.of_le (by decide)) n‖) := by
  have sm₄ : ContDiff ℝ 4 f := sm.of_le (by decide)
  have smoothJet (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using sm
    | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have g₄ : ContDiff ℝ 4 (iteratedDeriv 4 f) := (smoothJet 4).of_le (by decide)
  have h := abs_coeff (iteratedDeriv 4 f) (periodic_iterated per 4) g₄
  apply h.congr
  intro n
  rw [coeff_iterated_four per sm₄,phaseData_apply,norm_mul,norm_pow,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have nn : ‖(n:ℂ)‖^4=(n:ℝ)^4 := by
    change ‖((n:ℝ):ℂ)‖^4=_
    rw [Complex.norm_real,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]
  rw [nn]
  field_simp

end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.phaseData_fourth
