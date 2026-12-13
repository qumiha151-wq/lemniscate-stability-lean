import Migration.ScalarIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory Finset
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- The first n terms of the exponential on the imaginary axis. -/
def taylorDir (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range n, ((x:ℂ)*Complex.I)^j / (j.factorial:ℂ)

theorem taylorDir_cont (n : ℕ) : Continuous (taylorDir n) := by
  unfold taylorDir
  fun_prop

theorem taylorDir_zero (n : ℕ) : taylorDir (n+1) 0 = 1 := by
  rw [taylorDir,sum_range_succ']
  simp

theorem taylorDir_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorDir (n+1)) (Complex.I * taylorDir n x) x := by
  let a := fun (j : ℕ) (t : ℝ) => ((t:ℂ)*Complex.I)^j / (j.factorial:ℂ)
  have d (j : ℕ) : HasDerivAt (a (j+1)) (Complex.I * a j x) x := by
    have dx := (hasDerivAt_id' x).ofReal_comp.mul_const Complex.I
    apply ((dx.pow (j+1)).div_const ((j+1).factorial:ℂ)).congr_deriv
    have hj : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    simp only [a,Nat.factorial_succ,Nat.cast_mul,Complex.ofReal_one,Nat.add_sub_cancel]
    field_simp
  have e : taylorDir (n+1) = fun t => (∑ j ∈ range n, a (j+1) t) + (1:ℂ) := by
    funext t
    rw [taylorDir,sum_range_succ']
    simp [a]
  rw [e,taylorDir,mul_sum]
  exact (HasDerivAt.fun_sum (A:=fun j => a (j+1)) (A':=fun j => Complex.I * a j x)
    (u:=range n) (fun j _ => d j)).add_const 1

private def remDir (n : ℕ) (x : ℝ) := direction x - taylorDir n x

private theorem remDir_cont (n : ℕ) : Continuous (remDir n) :=
  ((Complex.continuous_ofReal.mul continuous_const).cexp).sub (taylorDir_cont n)

private theorem remDir_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (remDir (n+1)) (Complex.I * remDir n x) x := by
  apply ((direction_rate (hasDerivAt_id' x)).sub (taylorDir_deriv n x)).congr_deriv
  simp [remDir,mul_sub]

/-- Integrate on the real segment from zero to x. The initial remainder
has unit norm, so no exponential growth factor occurs. -/
theorem direction_taylor (n : ℕ) (x : ℝ) :
    ‖direction x - taylorDir n x‖ ≤ |x|^n/(n.factorial:ℝ) := by
  change ‖remDir n x‖ ≤ _
  induction n generalizing x with
  | zero => simp [remDir,taylorDir,ProjectedAngle.unit_direction]
  | succ n ih =>
    let D := fun t : ℝ => (Complex.I * remDir n (x*t)) * (x:ℂ)
    have d (t : ℝ) : HasDerivAt (fun y : ℝ => remDir (n+1) (x*y)) (D t) t := by
      have dx : HasDerivAt (fun y : ℝ => x*y) x t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul x
      exact (remDir_deriv n (x*t)).scomp t dx |>.congr_deriv (by
        simp only [D,Complex.real_smul,mul_comm])
    have c : Continuous D := (continuous_const.mul
      ((remDir_cont n).comp (continuous_const.mul continuous_id))).mul continuous_const
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
      (fun t _ => d t) (c.intervalIntegrable ..)
    have z : remDir (n+1) 0 = 0 := by simp [remDir,taylorDir_zero,direction]
    rw [mul_one,mul_zero,z,sub_zero] at e
    rw [←e]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    calc
      _ ≤ ∫ t in (0:ℝ)..1, (|x|^(n+1)/(n.factorial:ℝ)) * t^n := by
        have h : Continuous (fun t : ℝ => (|x|^(n+1)/(n.factorial:ℝ)) * t^n) := by fun_prop
        refine intervalIntegral.integral_mono_on zero_le_one (c.norm.intervalIntegrable ..)
          (h.intervalIntegrable ..) ?_
        intro t ht
        change ‖D t‖ ≤ _
        rw [show D t = Complex.I * remDir n (x*t) * x by rfl,norm_mul,norm_mul,
          Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
        apply (mul_le_mul_of_nonneg_right (ih (x*t)) (abs_nonneg x)).trans_eq
        rw [abs_mul,abs_of_nonneg ht.1,mul_pow,pow_succ]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,
          zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring

theorem mean_taylor_error (n : ℕ) {q : ℝ → ℝ} (cq : Continuous q) :
    ‖meanX (fun x => direction (q x)) - meanX (fun x => taylorDir n (q x))‖ ≤
      average (fun x => |q x|^n) / (n.factorial:ℝ) := by
  have ct : Continuous (fun x => direction (q x)) :=
    ((Complex.continuous_ofReal.comp cq).mul continuous_const).cexp
  have cp : Continuous (fun x => taylorDir n (q x)) := (taylorDir_cont n).comp cq
  have cr : Continuous (fun x => direction (q x) - taylorDir n (q x)) := ct.sub cp
  have ca : Continuous (fun x => |q x|^n/(n.factorial:ℝ)) := (cq.abs.pow n).div_const _
  unfold meanX average
  rw [← sub_div,← intervalIntegral.integral_sub (ct.intervalIntegrable ..)
    (cp.intervalIntegrable ..),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos period_pos,
    div_right_comm (∫ x in (0:ℝ)..period, |q x|^n) period,
    ← intervalIntegral.integral_div]
  apply div_le_div_of_nonneg_right _ period_pos.le
  apply (intervalIntegral.norm_integral_le_integral_norm period_pos.le).trans
  exact intervalIntegral.integral_mono_on period_pos.le (cr.norm.intervalIntegrable ..)
    (ca.intervalIntegrable ..) (fun x _ => direction_taylor n (q x))

theorem mean_taylor (n : ℕ) {q : ℝ → ℝ} (cq : Continuous q) :
    ‖meanX (fun x => direction (q x))‖ ≤ ‖meanX (fun x => taylorDir n (q x))‖ +
      average (fun x => |q x|^n) / (n.factorial:ℝ) := by
  have h := norm_sub_norm_le (meanX (fun x => direction (q x))) (meanX (fun x => taylorDir n (q x)))
  linarith only [h,mean_taylor_error n cq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.direction_taylor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_taylor_error
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_taylor

