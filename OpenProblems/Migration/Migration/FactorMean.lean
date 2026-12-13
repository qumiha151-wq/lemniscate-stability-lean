import Migration.FactorClosure

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate Flow
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Two one-sided periodic interpolation bounds give an estimate from
a period mean, independent of the discarded affine slope. -/
theorem periodic_mean_upper {F v : ℝ → ℝ} {p c δ m : ℝ} (pos : 0 < p) (hn : 0 ≤ δ)
    (per : Function.Periodic F p)
    (hd : ∀ y, HasDerivAt (fun x => F x + c*x) (v y) y)
    (herr : ∀ y ∈ Icc 0 p, |v y| ≤ δ) (hi : IntervalIntegrable F volume 0 p)
    (mean : (∫ y in (0:ℝ)..p, F y) ≤ p*m) (x : ℝ) :
    F x ≤ m + δ*p := by
  have opposite (y : ℝ) : HasDerivAt (fun u => -F u + (-c)*u) (-v y) y := by
    simpa only [Pi.neg_def,neg_add,neg_mul] using (hd y).neg
  have low (y : ℝ) : F x - δ*p ≤ F y := by
    have a := periodic_slope_upper pos hn per hd herr x
    have b := periodic_slope_upper (F:=fun u => -F u) (v:=fun u => -v u)
      pos hn (fun u => congrArg Neg.neg (per u)) opposite
      (fun u hu => by rw [abs_neg]; exact herr u hu) y
    linarith only [a,b]
  have h := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ => F x - δ*p)
    pos.le intervalIntegrable_const hi (fun u _ => low u)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left (h.trans mean) pos)

theorem Panel.top_factor_mean (P : Panel) {A : ℝ → ℝ} (ha : ∀ x, 0 ≤ A x)
    (hp : Function.Periodic A period) (da : Differentiable ℝ A)
    (err : ∀ x ∈ Icc 0 period, |deriv A x + (direction (P.f 0 x)).im| ≤ 1/10^6)
    (scale : P.ρ 0 ≤ 919711/100000)
    (hY : (∫ x in (0:ℝ)..period, (P.Y 0 x).im) ≤ period*(-82191/100000))
    (hA : (∫ x in (0:ℝ)..period, A x) ≤ period*(88591/1000000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  let F := fun x => (P.Y 0 x).im + P.ρ 0 * A x
  let c := P.ρ 0 * (centreDir P.f 0).im
  let v := fun y => P.ρ 0 * (deriv A y + (direction (P.f 0 y)).im)
  let δ : ℝ := (919711/100000)*(1/10^6)
  let m : ℝ := -82191/100000 + (919711/100000)*(88591/1000000)
  obtain ⟨_,sy,_,py,vel⟩ := raw_properties P.sf P.sr P.sb P.pf
  have hr := P.hr 0 P.start
  have per : Function.Periodic F period := by
    intro x
    simp only [F,Panel.Y,py 0 x,hp x]
  have d (y : ℝ) : HasDerivAt (fun x => F x + c*x) (v y) y := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (vel 0 y)
    apply ((h.add ((da y).hasDerivAt.const_mul (P.ρ 0))).add
      ((hasDerivAt_id' y).const_mul c)).congr_deriv
    simp only [v,c,Complex.imCLM_apply,Complex.mul_im,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have small (y : ℝ) (hy : y ∈ Icc 0 period) : |v y| ≤ δ := by
    unfold v
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul scale (err y hy) (abs_nonneg _) (by norm_num)
  have ci : Continuous (P.Y 0) := sy.continuous.comp (continuous_const.prodMk continuous_id)
  have iy : IntervalIntegrable (fun x => (P.Y 0 x).im) volume 0 period :=
    (Complex.continuous_im.comp ci).intervalIntegrable ..
  have ia : IntervalIntegrable (fun x => P.ρ 0 * A x) volume 0 period :=
    (continuous_const.mul da.continuous).intervalIntegrable ..
  have mean : (∫ x in (0:ℝ)..period, F x) ≤ period*m := by
    unfold F
    rw [intervalIntegral.integral_add iy ia,intervalIntegral.integral_const_mul]
    have b := mul_le_mul_of_nonneg_left hA hr.le
    have k := mul_le_mul_of_nonneg_right scale period_pos.le
    unfold m
    linarith only [hY,b,k]
  have width : m + δ*period ≤ -(7/1000) := by
    unfold m δ period
    linarith only [Real.pi_lt_d4]
  intro x
  have b := periodic_mean_upper (δ:=δ) period_pos (by unfold δ; positivity)
    per d small (iy.add ia) mean x
  exact (le_add_of_nonneg_right (mul_nonneg hr.le (ha x))).trans (b.trans width)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.periodic_mean_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.top_factor_mean
