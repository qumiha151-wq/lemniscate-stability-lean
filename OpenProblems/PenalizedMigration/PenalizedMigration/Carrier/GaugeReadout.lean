import PenalizedMigration.Carrier.TrajectoryIdentity

/-! # Recover the first derivative and identify both stress and tangential velocity -/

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

theorem Gauge.derivative (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    HasDerivAt (D.position t) ((NativeGauge.radius D t:ℂ)*direction (theta D a t x)) x := by
  have d := Flow.joint_smooth_space_slice (f := D.position) D.joint_smooth i
  apply ((d.differentiable (by simp) x).hasDerivAt).congr_deriv
  rw [← p.lift u i,Flow.tangent,Flow.arcDerivative,Complex.real_smul,p.uniform t i x,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (NativeGauge.radius_pos D i).ne')]

theorem Gauge.read_stress (p : Gauge D) (u : a ∈ J) (i : t ∈ J) :
    NativeGauge.stressDensity D t = AngleRecovery.stress (theta D a t) := by
  obtain ⟨s,v⟩ := NativeGauge.lifted_jets D p.uniform i _ ((p.smooth u i).of_le (by decide))
    (p.lift u i)
  funext x
  rw [NativeGauge.stressDensity,AngleRecovery.stress,s,v]

theorem Gauge.read_tangential (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    NativeGauge.radius D t ^ 3 * D.frameTangential t x = tangentRate (theta D a t) x := by
  obtain ⟨s,v⟩ := NativeGauge.lifted_jets D p.uniform i _ ((p.smooth u i).of_le (by decide))
    (p.lift u i)
  rw [tangentRate,← p.primitive i (p.smooth u i) (p.lift u i),NativeGauge.primitive,
    s,v,add_sub_cancel_right,NativeGauge.drift]

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.derivative
#print axioms MigrationGeometry.Carrier.Winding.Gauge.read_stress
#print axioms MigrationGeometry.Carrier.Winding.Gauge.read_tangential
