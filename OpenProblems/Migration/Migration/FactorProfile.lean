import Migration.FactorMean

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Height of the primitive after subtracting the mean tangent. -/
def verticalProfile (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..x, (direction (f u)).im) -
    x / period * (∫ u in (0:ℝ)..period, (direction (f u)).im)

/-- Height relative to the parameter mean, in units of the radius. -/
def centeredProfile (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  verticalProfile f x - (∫ u in (0:ℝ)..period, verticalProfile f u)/period

variable {f : ℝ → ℝ}

private theorem vertical_cont (cf : Continuous f) :
    Continuous (fun x => (direction (f x)).im) :=
  Complex.continuous_im.comp (((Complex.continuous_ofReal.comp cf).mul continuous_const).cexp)

theorem verticalProfile_deriv (cf : Continuous f) (x : ℝ) :
    HasDerivAt (verticalProfile f) ((direction (f x)).im -
      (∫ u in (0:ℝ)..period, (direction (f u)).im)/period) x := by
  have cv := vertical_cont cf
  have d := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 x)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  apply (d.sub (((hasDerivAt_id' x).div_const period).mul_const
    (∫ u in (0:ℝ)..period, (direction (f u)).im))).congr_deriv
  ring

theorem verticalProfile_periodic (cf : Continuous f) (pf : Function.Periodic f period) :
    Function.Periodic (verticalProfile f) period := by
  let v := fun x => (direction (f x)).im
  have cv : Continuous v := vertical_cont cf
  have pv : Function.Periodic v period := fun x =>
    congrArg (fun y => (direction y).im) (pf x)
  intro x
  have shift : (∫ u in (0:ℝ)..x+period, v u) =
      (∫ u in (0:ℝ)..x, v u) + (∫ u in (0:ℝ)..period, v u) := by
    simpa only [zero_add] using
      pv.intervalIntegral_add_eq_add 0 x (fun a b => cv.intervalIntegrable a b)
  unfold verticalProfile
  unfold v at shift
  rw [shift,add_div,div_self period_pos.ne']
  ring

theorem centeredProfile_mean (cf : Continuous f) :
    (∫ u in (0:ℝ)..period, centeredProfile f u) = 0 := by
  have cv : Continuous (verticalProfile f) :=
    continuous_iff_continuousAt.mpr fun x => (verticalProfile_deriv cf x).continuousAt
  unfold centeredProfile
  rw [intervalIntegral.integral_sub (cv.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel₀ _ period_pos.ne',sub_self]

/-- A certificate using only the angle and a nonnegative periodic majorant.
The bound is independent of the initial position and physical radius. -/
theorem centered_bound {f A : ℝ → ℝ} (cf : Continuous f) (pf : Function.Periodic f period)
    (ha : ∀ x, 0 ≤ A x) (hp : Function.Periodic A period) (da : Differentiable ℝ A)
    (err : ∀ x ∈ Icc 0 period, |deriv A x + (direction (f x)).im| ≤ 1/10^6)
    (hA : (∫ x in (0:ℝ)..period, A x) ≤ period*(88591/1000000)) (x : ℝ) :
    centeredProfile f x ≤ 88598/1000000 := by
  let F := fun y => centeredProfile f y + A y
  let c := (∫ u in (0:ℝ)..period, (direction (f u)).im)/period
  have per : Function.Periodic F period := by
    intro y
    simp only [F,centeredProfile,verticalProfile_periodic cf pf y,hp y]
  have hd (y : ℝ) : HasDerivAt (fun u => F u + c*u) (deriv A y + (direction (f y)).im) y := by
    have d : HasDerivAt (centeredProfile f) ((direction (f y)).im - c) y :=
      (verticalProfile_deriv cf y).sub_const _
    apply ((d.add (da y).hasDerivAt).add ((hasDerivAt_id' y).const_mul c)).congr_deriv
    ring
  have cv : Continuous (verticalProfile f) :=
    continuous_iff_continuousAt.mpr fun y => (verticalProfile_deriv cf y).continuousAt
  have ci : IntervalIntegrable (centeredProfile f) volume 0 period :=
    (cv.sub continuous_const).intervalIntegrable ..
  have ai : IntervalIntegrable A volume 0 period := da.continuous.intervalIntegrable ..
  have mi : (∫ y in (0:ℝ)..period, F y) ≤ period*(88591/1000000) := by
    unfold F
    rw [intervalIntegral.integral_add ci ai,centeredProfile_mean cf,zero_add]
    exact hA
  have b := periodic_mean_upper period_pos (by norm_num : (0:ℝ) ≤ 1/10^6)
    per hd err (ci.add ai) mi x
  refine (le_add_of_nonneg_right (ha x)).trans (b.trans ?_)
  unfold period
  linarith only [Real.pi_lt_d4]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.verticalProfile_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.verticalProfile_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centeredProfile_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centered_bound
