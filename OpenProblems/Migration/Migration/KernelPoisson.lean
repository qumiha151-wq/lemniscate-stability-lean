import Migration.ClockworkFinal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! An elementary primitive for the Poisson weight on one turn. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open GeometricRate PhysicalModes
set_option maxHeartbeats 800000

theorem poisson_den (q x : ℝ) :
    ‖(1:ℂ) - (q:ℂ)*direction x‖^2 =
      (1 - q*Real.cos x)^2 + (q*Real.sin x)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,direction,Complex.exp_mul_I,
    ← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp [sq,-Complex.ofReal_sin,-Complex.ofReal_cos]

private theorem real_den_pos {q : ℝ} (hq : 0 ≤ q) (h : q < 1) (x : ℝ) :
    0 < 1 - q*Real.cos x :=
  sub_pos.mpr ((mul_le_of_le_one_right hq (Real.cos_le_one x)).trans_lt h)

theorem poisson_den_pos {q : ℝ} (hq : 0 ≤ q) (h : q < 1) (x : ℝ) :
    0 < ‖(1:ℂ) - (q:ℂ)*direction x‖^2 := by
  rw [poisson_den]
  exact add_pos_of_pos_of_nonneg (pow_pos (real_den_pos hq h x) 2) (sq_nonneg _)

private theorem atan_ratio {a b : ℝ → ℝ} {x u v : ℝ} (ha : HasDerivAt a u x)
    (hb : HasDerivAt b v x) (pos : 0 < a x) :
    HasDerivAt (fun y => Real.arctan (b y / a y))
      ((v * a x - b x * u) / (a x ^ 2 + b x ^ 2)) x := by
  apply (hb.div ha pos.ne').arctan.congr_deriv
  have d : 0 < a x ^ 2 + b x ^ 2 := by positivity
  rw [Pi.div_apply]
  field_simp

private def poissonPrimitive (q x : ℝ) :=
  (x + 2 * Real.arctan (q*Real.sin x / (1 - q*Real.cos x))) / (1-q^2)

private theorem poissonPrimitive_deriv {q : ℝ} (hq : 0 ≤ q) (h : q < 1) (x : ℝ) :
    HasDerivAt (poissonPrimitive q) (‖(1:ℂ) - (q:ℂ)*direction x‖^2)⁻¹ x := by
  have hr := atan_ratio (((Real.hasDerivAt_cos x).const_mul q).const_sub 1)
    ((Real.hasDerivAt_sin x).const_mul q) (real_den_pos hq h x)
  apply (((hasDerivAt_id' x).add (hr.const_mul 2)).div_const (1-q^2)).congr_deriv
  have pos : 0 < 1-q^2 := by nlinarith
  have den := poisson_den_pos hq h x
  rw [poisson_den] at den ⊢
  rw [← mul_div_assoc,one_add_div den.ne',div_eq_iff pos.ne',← div_eq_inv_mul,
    div_left_inj' den.ne']
  linear_combination -q^2 * (Real.sin_sq_add_cos_sq x)

theorem poisson_integral {q : ℝ} (hq : 0 ≤ q) (h : q < 1) :
    (∫ x in (0:ℝ)..period, (‖(1:ℂ) - (q:ℂ)*direction x‖^2)⁻¹) =
      period/(1-q^2) := by
  have c : Continuous (fun x => (‖(1:ℂ) - (q:ℂ)*direction x‖^2)⁻¹) :=
    Continuous.inv₀ (by unfold direction; fun_prop) (fun x => (poisson_den_pos hq h x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => poissonPrimitive_deriv hq h x)
    (c.intervalIntegrable ..)]
  simp [poissonPrimitive,period,Real.sin_two_pi]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.poisson_den_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.poisson_integral
