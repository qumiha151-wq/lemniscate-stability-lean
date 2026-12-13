import Migration.ContinuationPath

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.native (p : PhasePath h θ) (r : ℝ) :
    SmoothNative 0 h (radiusFromPhase r θ) θ := by
  have joint := joint_one_of_partials isOpen_Ioo θ (fun t => phaseRate (θ t))
    (fun t => iteratedDeriv 1 (θ t)) p.rhs_cont.continuousOn (p.joint 1).continuousOn
    p.rate (fun t _ x => by simpa only [iteratedDeriv_zero] using diff_jet (p.smooth t) 0 x)
  have rc := (radial_quantities θ r p.cont (p.joint 1) (p.joint 2) (p.joint 3)).1
  refine ⟨?_, ?_, fun t _ => (p.smooth t).of_le (by decide), fun t _ => p.periodic t,
    fun t _ => p.r_rate r t, p.rate⟩
  · exact ((Complex.continuous_ofReal.comp (rc.continuous.comp continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp p.cont).mul (continuous_const (y:=Complex.I))))).continuousOn
  · have dur : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => radiusFromPhase r θ z.1)
        (Ioo 0 h ×ˢ (univ : Set ℝ)) := (rc.comp contDiff_fst).contDiffOn
    have rz := Complex.ofRealCLM.contDiff.comp_contDiffOn dur
    have fz := Complex.ofRealCLM.contDiff.comp_contDiffOn joint
    exact rz.mul ((fz.mul (contDiffOn_const (c:=Complex.I))).cexp)

private theorem tangent_unit_norm (y : ℝ) : ‖direction y‖ = 1 := by
  simp [direction, Complex.norm_exp]

private theorem tangent_arc_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    ‖direction (f x) - direction (f 0)‖ ≤ ∫ y in (0:ℝ)..period, |iteratedDeriv 1 f y| := by
  let d := fun y => ((iteratedDeriv 1 f y : ℝ) : ℂ) * Complex.I * direction (f y)
  have cd : Continuous d :=
    ((Complex.continuous_ofReal.comp (smooth_jet sm 1)).mul continuous_const).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sm.continuous).mul
        (continuous_const (y:=Complex.I))))
  have hd (y : ℝ) : HasDerivAt (fun s => direction (f s)) (d y) y :=
    direction_rate (show HasDerivAt f (iteratedDeriv 1 f y) y by
      simpa only [iteratedDeriv_zero] using diff_jet sm 0 y)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (fun y _ => hd y) (cd.intervalIntegrable ..)]
  apply (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
  have norm (y : ℝ) : ‖d y‖ = |iteratedDeriv 1 f y| := by
    simp [d, tangent_unit_norm]
  simp_rw [norm]
  exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((smooth_jet sm 1).abs.intervalIntegrable ..)

private theorem tangent_integral_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (closed : (∫ x in (0:ℝ)..period, direction (f x)) = 0) :
    1 ≤ ∫ y in (0:ℝ)..period, |iteratedDeriv 1 f y| := by
  have c : Continuous (fun x => direction (f x)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp sm.continuous).mul (continuous_const (y:=Complex.I)))
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun x => direction (f x) - direction (f 0))
    (C:=∫ y in (0:ℝ)..period, |iteratedDeriv 1 f y|)
    (fun x hx => tangent_arc_bound sm x (by
      rw [uIoc_of_le period_pos.le] at hx
      exact Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
    closed, zero_sub, norm_neg, intervalIntegral.integral_const, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_of_pos period_pos, tangent_unit_norm, mul_one] at b
  nlinarith only [b, period_pos]

/-- Closure forces positive angular energy on every slice, including the end times. -/
theorem PhasePath.jet_floor (p : PhasePath h θ) (r : ℝ) (hr : 0 < r)
    (closed : (∫ x in (0:ℝ)..period, density (radiusFromPhase r θ) θ 0 x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 h) : 1 ≤ period * jetEn 1 (θ t) := by
  have htang := (period_displacement (p.native r) ht).trans closed
  unfold density at htang
  rw [intervalIntegral.integral_const_mul] at htang
  have nz : (radiusFromPhase r θ t : ℂ) ≠ 0 := by exact_mod_cast (metric_positive hr θ t).ne'
  have lo := tangent_integral_bound (p.smooth t) ((mul_eq_zero.mp htang).resolve_left nz)
  let v := iteratedDeriv 1 (θ t)
  have cv : Continuous v := smooth_jet (p.smooth t) 1
  have cp : Continuous (fun x => period^2 * (v x)^2) := (cv.pow 2).const_mul _
  have pt (x : ℝ) (_ : x ∈ Icc 0 period) :
      2 * period * |v x| ≤ period^2 * (v x)^2 + 1 := by
    have e := sq_nonneg (period * |v x| - 1)
    rw [sub_sq, mul_pow, sq_abs] at e
    linarith only [e]
  have c1 : Continuous (fun x => 2 * period * |v x|) := cv.abs.const_mul _
  have c2 : Continuous (fun x => period^2 * (v x)^2 + 1) := cp.add continuous_const
  have est := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (c1.intervalIntegrable ..) (c2.intervalIntegrable ..) pt
  rw [intervalIntegral.integral_add (cp.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at est
  change 1 ≤ ∫ x in (0:ℝ)..period, |v x| at lo
  change 1 ≤ period * (∫ x in (0:ℝ)..period, (v x)^2)
  apply le_of_mul_le_mul_left _ period_pos
  linarith only [est, mul_le_mul_of_nonneg_left lo period_pos.le]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.native
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.jet_floor
