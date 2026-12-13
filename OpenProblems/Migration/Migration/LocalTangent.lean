import Migration.ScalarFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {q f V : ℝ → ℝ} {W : ℝ → ℂ} {e₀ e₁ d₀ S eU M ε : ℝ}

/-- The computed mode W omits the half turn. The transported tangent is
therefore compared to minus the exact unit direction. -/
theorem tangent_transport (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ e₀)
    (err : ∀ x ∈ Icc 0 period, ‖deriv W x - ((deriv q x:ℝ):ℂ)*Complex.I*W x‖ ≤ e₁)
    (phase : ∀ x ∈ Icc 0 period, |f x - (q x + Real.pi)| ≤ d₀)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    ‖W x + direction (f x)‖ ≤ e₀ + 7*e₁ + d₀ := by
  have h := factor_transport dq dw start err x hx
  have d := (dir_lip _ _).trans (phase x hx)
  have turn : direction (q x + Real.pi) = -direction (q x) := by
    simp [direction, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  rw [turn] at d
  have nonneg := (norm_nonneg _).trans (err x hx)
  have len : period ≤ 7 := by unfold period; linarith only [Real.pi_lt_d4]
  rw [show W x + direction (f x) =
    W x - direction (q x) + (direction (f x) - -direction (q x)) by ring]
  exact (norm_add_le ..).trans (add_le_add
    (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right len nonneg) _)) d)

theorem meanX_im_product {v : ℝ → ℝ} {w : ℝ → ℂ} (cv : Continuous v) (cw : Continuous w) :
    (meanX (fun x => (v x:ℂ) * w x)).im = average (fun x => v x * (w x).im) := by
  have c : Continuous (fun x => (v x:ℂ) * w x) :=
    (Complex.continuous_ofReal.comp cv).mul cw
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ:=volume) (a:=0) (b:=period)
    (c.intervalIntegrable ..)
  simp only [Complex.imCLM_apply,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
  rw [meanX,Complex.div_ofReal_im,average,h]

/-- The scale S can already be included in the polynomial V. This bound
does not require a bound on the norm of W. -/
theorem center_approx (sf : ContDiff ℝ ∞ f) (cv : Continuous V) (cw : Continuous W)
    (close : ∀ x ∈ Icc 0 period, |S*scalarU f x - V x| ≤ eU)
    (bound : ∀ x ∈ Icc 0 period, |V x| ≤ M)
    (tangent : ∀ x ∈ Icc 0 period, ‖W x + direction (f x)‖ ≤ ε) :
    |S*(centerRate f).im + average (fun x => V x * (W x).im)| ≤ eU + M*ε := by
  have cu : Continuous (scalarU f) :=
    continuous_iff_continuousAt.mpr fun x => (scalarU_deriv sf x).continuousAt
  have ct : Continuous (fun x => direction (f x)) :=
    ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const).cexp
  let U := fun x => scalarU f x * (direction (f x)).im
  let A := fun x => V x * (W x).im
  have cU : Continuous U := cu.mul (Complex.continuous_im.comp ct)
  have cA : Continuous A := cv.mul (Complex.continuous_im.comp cw)
  have point (x : ℝ) (hx : x ∈ Icc 0 period) : |S*U x + A x| ≤ eU + M*ε := by
    have e := (Complex.abs_im_le_norm _).trans (tangent x hx)
    rw [Complex.add_im] at e
    have one := (Complex.abs_im_le_norm _).trans (dir_unit (f x)).le
    have pos := (abs_nonneg _).trans (bound x hx)
    rw [show S*U x + A x =
      (S*scalarU f x - V x)*(direction (f x)).im + V x*((W x).im + (direction (f x)).im)
      by unfold U A; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) one).trans (close x hx))
      (mul_le_mul (bound x hx) e (abs_nonneg _) pos)
  have t : (centerRate f).im = average U := meanX_im_product cu ct
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=period)
    (f:=fun x => S*U x + A x) (C:=eU + M*ε) (fun x hx => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le period_pos.le] at hx
      exact point x (Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_add (f:=fun x => S*U x) (g:=A)
    ((cU.const_mul S).intervalIntegrable ..) (cA.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,Real.norm_eq_abs,sub_zero,abs_of_pos period_pos] at h
  change |S*(centerRate f).im + average A| ≤ _
  rw [t,average,average,← mul_div_assoc,← add_div,abs_div,abs_of_pos period_pos,
    div_le_iff₀ period_pos]
  simpa only [mul_comm] using h

theorem center_transport (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ e₀)
    (err : ∀ x ∈ Icc 0 period, ‖deriv W x - ((deriv q x:ℝ):ℂ)*Complex.I*W x‖ ≤ e₁)
    (phase : ∀ x ∈ Icc 0 period, |f x - (q x + Real.pi)| ≤ d₀)
    (sf : ContDiff ℝ ∞ f) (cv : Continuous V)
    (close : ∀ x ∈ Icc 0 period, |S*scalarU f x - V x| ≤ eU)
    (bound : ∀ x ∈ Icc 0 period, |V x| ≤ M) :
    |S*(centerRate f).im + average (fun x => V x * (W x).im)| ≤
      eU + M*(e₀ + 7*e₁ + d₀) :=
  center_approx sf cv dw.continuous close bound (tangent_transport dq dw start err phase)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.tangent_transport
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.meanX_im_product
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.center_approx
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.center_transport
