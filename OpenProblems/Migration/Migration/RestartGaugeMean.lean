import Migration.RestartGaugeMetric

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

def mean (g:ℝ→ℝ) := (∫s in (0:ℝ)..D.period,g s)/D.period

theorem tangent_speed_periodic {t:ℝ} (ht:t∈J) :
    Function.Periodic (D.frameTangential t) D.period := by
  intro s
  simp only [SmoothPeriodicImmersion.frameTangential,D.velocity_periodic ht s,
    tangent_periodic (D.position_slice_smooth ht) (D.periodic t ht) s]

theorem turn_periodic {t:ℝ} (ht:t∈J) : Function.Periodic (turn D t) D.period := by
  intro s
  simp only [turn,curvature_periodic (D.position_slice_smooth ht) (D.immersion t ht) (D.periodic t ht) s]

theorem primitive_periodic {t:ℝ} (ht:t∈J) : Function.Periodic (primitive D t) D.period := by
  intro s
  simp only [primitive,drift,bend,tangent_speed_periodic D ht s,turn_periodic D ht s,
    curvatureGradient_periodic (D.position_slice_smooth ht) (D.immersion t ht) (D.periodic t ht) s]

private theorem smooth_turn_bend (uniform:Uniform D) {t:ℝ} (ht:t∈J) :
    Continuous (turn D t) ∧ Continuous (bend D t) :=
  ⟨continuous_iff_continuousAt.mpr (fun s=>(turn_deriv D uniform ht s).continuousAt),
   continuous_iff_continuousAt.mpr (fun s=>(bend_deriv D uniform ht s).continuousAt)⟩

theorem radius_identity (flow:D.HasElasticNormalVelocity) (uniform:Uniform D) {t:ℝ} (ht:t∈J) :
    (radius D t)^3*deriv (radius D) t = -mean D (stressDensity D t) := by
  let C:=(radius D t)^3*deriv (radius D) t
  obtain ⟨cv,cw⟩:=smooth_turn_bend D uniform ht
  have cs : Continuous (stressDensity D t) := (cw.pow 2).sub ((cv.pow 4).div_const 2)
  have integ:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=D.period)
    (f:=primitive D t) (f':=fun s=>stressDensity D t s+C)
    (fun s _=>primitive_raw_deriv D flow uniform ht s) ((cs.add continuous_const).intervalIntegrable ..)
  have edge : primitive D t D.period=primitive D t 0 := by simpa using primitive_periodic D ht 0
  rw [edge,sub_self,intervalIntegral.integral_add (f:=stressDensity D t) (g:=fun _:ℝ=>C)
    (cs.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at integ
  change C= -((∫s in (0:ℝ)..D.period,stressDensity D t s)/D.period)
  field_simp [D.period_pos.ne']
  linarith

theorem primitive_deriv (flow:D.HasElasticNormalVelocity) (uniform:Uniform D) {t:ℝ} (ht:t∈J) (s:ℝ) :
    HasDerivAt (primitive D t) (stressDensity D t s-mean D (stressDensity D t)) s := by
  have p:=primitive_raw_deriv D flow uniform ht s
  rwa [radius_identity D flow uniform ht,←sub_eq_add_neg] at p

private theorem integral_turn_bend (uniform:Uniform D) {t:ℝ} (ht:t∈J) :
    (∫s in (0:ℝ)..D.period,turn D t s*bend D t s)=0 := by
  obtain ⟨cv,cw⟩:=smooth_turn_bend D uniform ht
  have derivSq (s:ℝ) : HasDerivAt (fun y=>(turn D t y)^2/2) (turn D t s*bend D t s) s :=
    (((turn_deriv D uniform ht s).pow 2).div_const 2).congr_deriv (by ring)
  have edge : turn D t D.period=turn D t 0 := by simpa using turn_periodic D ht 0
  simpa only [edge,sub_self] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=D.period) (fun s _=>derivSq s) ((cv.mul cw).intervalIntegrable ..))

theorem mean_primitive (uniform:Uniform D) {t:ℝ} (ht:t∈J) :
    mean D (primitive D t)=(radius D t)^3*mean D (D.frameTangential t) := by
  obtain ⟨cv,cw⟩:=smooth_turn_bend D uniform ht
  have ca:Continuous (drift D t) := (D.frameTangential_smooth ht).continuous.const_mul _
  unfold mean primitive
  rw [intervalIntegral.integral_add (f:=drift D t) (g:=fun s=>turn D t s*bend D t s)
    (ca.intervalIntegrable ..) ((cv.mul cw).intervalIntegrable ..),integral_turn_bend D uniform ht,
    add_zero,show drift D t=(fun s=>(radius D t)^3*D.frameTangential t s) from rfl,
    intervalIntegral.integral_const_mul]
  ring

/-- Physical radius obeys the native-time logarithmic radius equation. -/
theorem log_radius_native (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    {t τ:ℝ} {clock:ℝ→ℝ} (ht:t∈J) (atClock:clock τ=t)
    (speedClock:HasDerivAt clock ((radius D t)^4) τ) :
    HasDerivAt (fun q=>Real.log (radius D (clock q))) (-mean D (stressDensity D t)) τ := by
  have outer:HasDerivAt (fun q=>Real.log (radius D q)) (deriv (radius D) t/radius D t) (clock τ) := by
    rw [atClock]
    exact (radius_hasDerivAt D t ht).log (radius_pos D ht).ne'
  apply (outer.comp τ speedClock).congr_deriv
  rw [←radius_identity D flow uniform ht]
  field_simp [(radius_pos D ht).ne']

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.radius_identity
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.primitive_deriv
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.mean_primitive
