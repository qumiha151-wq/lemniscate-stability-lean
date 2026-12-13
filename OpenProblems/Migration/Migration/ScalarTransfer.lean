import Migration.ScalarParseval

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- A constant phase offset rotates the mean tangent without changing its norm.
The remaining angular error is controlled in normalized L². -/
theorem transfer_mean {f q : ℝ → ℝ} {a : ℝ} (cf : Continuous f) (cq : Continuous q)
    (dist : (∫ x in (0:ℝ)..period, (f x - a - q x)^2) ≤ period*(3/5)^2)
    (small : ‖meanX (fun x => direction (q x))‖ ≤ 1/15) :
    ‖meanX (fun x => direction (f x))‖ ≤ 2/3 := by
  let F := fun x => direction (f x)
  let Q := fun x => direction (q x)
  let U := fun x => F x - direction a * Q x
  have cF : Continuous F := ((Complex.continuous_ofReal.comp cf).mul continuous_const).cexp
  have cQ : Continuous Q := ((Complex.continuous_ofReal.comp cq).mul continuous_const).cexp
  have cU : Continuous U := cF.sub (continuous_const.mul cQ)
  have cD : Continuous (fun x => (f x - a - q x)^2) :=
    ((cf.sub continuous_const).sub cq).pow 2
  have point (x : ℝ) : 2*(3/5)*‖U x‖ ≤ (3/5)^2 + (f x - a - q x)^2 := by
    have close : ‖U x‖ ≤ |f x - a - q x| := by
      have h := dir_lip (f x) (a + q x)
      rw [← sub_sub] at h
      have e : direction (a + q x) = direction a * Q x := by
        simp only [Q,direction,Complex.ofReal_add,add_mul,Complex.exp_add]
      rw [e] at h
      exact h
    have u := sq_nonneg (|f x - a - q x| - 3/5)
    nlinarith only [close,u,sq_abs (f x - a - q x)]
  have h := intervalIntegral.integral_mono_on (μ:=volume)
    (g:=fun x => (3/5)^2 + (f x - a - q x)^2) period_pos.le
    ((cU.norm.const_mul (2*(3/5))).intervalIntegrable ..)
    ((continuous_const.add cD).intervalIntegrable ..) (fun x _ => point x)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    (cD.intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have um : ‖meanX U‖ ≤ 3/5 := by
    rw [meanX,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos period_pos,
      div_le_iff₀ period_pos]
    apply (intervalIntegral.norm_integral_le_integral_norm period_pos.le).trans
    linarith only [h,dist]
  have eq : meanX U = meanX F - direction a * meanX Q := by
    unfold meanX U
    rw [intervalIntegral.integral_sub (g:=fun x => direction a * Q x) (cF.intervalIntegrable ..)
      ((continuous_const.mul cQ).intervalIntegrable ..),intervalIntegral.integral_const_mul,
      sub_div,mul_div_assoc]
  rw [eq] at um
  have tri := norm_add_le (meanX F - direction a * meanX Q) (direction a * meanX Q)
  rw [sub_add_cancel,norm_mul,dir_unit,one_mul] at tri
  change ‖meanX F‖ ≤ _
  change ‖meanX Q‖ ≤ _ at small
  linarith only [tri,um,small]

/-- Taking the real part of a positive-frequency sum contributes the
factor two to the normalized square of twice its real part. -/
theorem spectral_value_square (S : Finset ℤ) (c : ℤ → ℂ) (pos : ∀ k ∈ S, 0 < k) :
    (∫ x in (0:ℝ)..period, (2*(factor S c x).re)^2) = 2*period * ∑ k ∈ S, ‖c k‖^2 := by
  have cs : Continuous (factorSquare S c) := (factor_cont S c).norm.pow 2
  have cz : Continuous (fun x => (factor S c x * factor S c x).re) :=
    Complex.continuous_re.comp ((factor_cont S c).mul (factor_cont S c))
  calc
    _ = ∫ x in (0:ℝ)..period, 2*(factorSquare S c x + (factor S c x * factor S c x).re) := by
      apply intervalIntegral.integral_congr
      intro x _
      change (2*(factor S c x).re)^2 = 2*(‖factor S c x‖^2 + (factor S c x * factor S c x).re)
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (cs.intervalIntegrable ..) (cz.intervalIntegrable ..),
        spectral_zero_square S c pos,add_zero,factorSquare_integral,← mul_assoc (2:ℝ) period]

theorem transfer_coeff {f q : ℝ → ℝ} (S : Finset ℤ) (c : ℤ → ℂ) (a : ℝ)
    (rep : ∀ x, f x - a - q x = 2*(factor S c x).re) (pos : ∀ k ∈ S, 0 < k)
    (cf : Continuous f) (cq : Continuous q) (dist : ∑ k ∈ S, ‖c k‖^2 ≤ 9/50)
    (small : ‖meanX (fun x => direction (q x))‖ ≤ 1/15) :
    ‖meanX (fun x => direction (f x))‖ ≤ 2/3 := by
  refine transfer_mean (a:=a) cf cq ?_ small
  simp_rw [rep]
  rw [spectral_value_square S c pos]
  linarith only [mul_le_mul_of_nonneg_left dist period_pos.le]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.transfer_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.spectral_value_square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.transfer_coeff
