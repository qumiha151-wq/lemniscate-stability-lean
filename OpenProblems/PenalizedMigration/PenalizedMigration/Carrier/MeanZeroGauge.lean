import PenalizedMigration.Carrier.FreeAngularInput

/-! # The material primitive is forced by the zero mean of tangential speed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open GeometricRate
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t : ℝ}

structure Gauge (D : Flow.SmoothPeriodicImmersion J) : Prop where
  conn : OrdConnected J
  law : D.HasElasticNormalVelocity
  uniform : NativeGauge.Uniform D
  per : D.period = period
  zero : ∀ t ∈ J, NativeGauge.mean D (D.frameTangential t) = 0

theorem Gauge.mean (p : Gauge D) (f : ℝ → ℝ) :
    NativeGauge.mean D f = AngleRecovery.average f := by
  rw [NativeGauge.mean,AngleRecovery.average,p.per]

theorem Gauge.primitive (p : Gauge D) (u : t ∈ J) {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f)
    (k : ∀ x, Flow.tangent (D.position t) x = direction (f x)) (x : ℝ) :
    NativeGauge.primitive D t x = integralStress f x -
      AngleRecovery.average (integralStress f) := by
  let U := NativeGauge.primitive D t
  have d (r : ℝ) : HasDerivAt U
      (AngleRecovery.stress f r - AngleRecovery.average (AngleRecovery.stress f)) r := by
    rw [← p.mean]
    exact NativeGauge.lifted_primitive_deriv D p.law p.uniform u f (s.of_le (by decide)) k r
  have j (r : ℝ) : HasDerivAt (fun y => U y - integralStress f y) 0 r := by
    exact ((d r).sub (integralStress_deriv s r)).congr_deriv (sub_self _)
  have e : U = fun y => integralStress f y + (U x-integralStress f x) := by
    funext y
    have v := is_const_of_deriv_eq_zero (fun r => (j r).differentiableAt)
      (fun r => (j r).deriv) y x
    linarith
  have b : AngleRecovery.average U = 0 := by
    rw [← p.mean,NativeGauge.mean_primitive D p.uniform u,p.zero t u,mul_zero]
  have i : Continuous (integralStress f) := continuous_iff_continuousAt.mpr
    (fun r => (integralStress_deriv s r).continuousAt)
  rw [e,AngleRecovery.average,intervalIntegral.integral_add
    (i.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,add_div,mul_div_cancel_left₀ _ PhysicalModes.period_pos.ne'] at b
  change U x = _
  unfold AngleRecovery.average
  linarith

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.primitive
