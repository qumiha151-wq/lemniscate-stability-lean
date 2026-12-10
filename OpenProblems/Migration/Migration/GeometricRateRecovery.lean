import Migration.AngleVelocityRecovery
import Migration.GeometricClockRecovery

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.OneSided.Realization
open Flow NativeGauge PhysicalModes

variable {a b:ℝ} {D:ClosedMaterial a b} {ab:a<b} {φ:ℝ→ℝ} (R:Realization D ab φ)

theorem log_metric_rate {τ:ℝ} (ht:τ∈Ioo 0 R.duration) :
    HasDerivAt (fun r=>Real.log (R.metricAt r))
      (-AngleRecovery.average (AngleRecovery.stress (R.phaseAt τ))) τ := by
  let E:=physical R.F ab
  have hi:=R.inside ht
  have hc:=Ioo_subset_Icc_self ht
  have h:=log_radius_native E R.normal_law R.physical_uniform hi rfl (R.clock_rate ht)
  rw [AngleRecovery.stress_of_lift E R.physical_uniform hi (R.phase_smooth hc) (R.lift_at hc)] at h
  have per:E.period=PhysicalModes.period:=R.period_eq
  change HasDerivAt (fun r=>Real.log (radius E (R.clock r))) _ τ
  simpa only [mean,per,AngleRecovery.average] using h

/-- Every actual normalized label moves at a velocity determined by
the real angular trace and the current radius in native time. -/
theorem position_rate {τ:ℝ} (ht:τ∈Ioo 0 R.duration) (x:ℝ) :
    HasDerivAt (fun r=>R.positionAt r x)
      (R.metricAt τ • AngleRecovery.velocity (R.phaseAt τ) x) τ := by
  let E:=physical R.F ab
  have hi:=R.inside ht
  have hc:=Ioo_subset_Icc_self ht
  have rate:=AngleRecovery.velocity_of_lift E R.normal_law R.physical_uniform R.period_eq
    hi (R.phase_smooth hc) (R.lift_at hc) (R.zero_mean _ hi) x
  have d:=(E.position_time_hasDerivAt hi x).scomp τ (R.clock_rate ht)
  apply d.congr_deriv
  change (R.metricAt τ)^4 • E.velocity (R.clock τ) x=_
  change (R.metricAt τ)^3 • E.velocity (R.clock τ) x=_ at rate
  rw [←rate,smul_smul,pow_succ']

end MigrationGeometry.RestartDuhamel.OneSided.Realization
#print axioms MigrationGeometry.RestartDuhamel.OneSided.Realization.position_rate
