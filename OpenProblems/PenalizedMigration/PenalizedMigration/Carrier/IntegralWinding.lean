import PenalizedMigration.Carrier.MaterialLift

/-! # Identify the real increment with the geometric integer rotation number -/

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

theorem direction_return (m q : ℝ) : direction (q + m*period) = direction q ↔
    ∃ n : ℤ, m = (n:ℝ) := by
  rw [direction,direction,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  rw [Complex.ofReal_add,Complex.ofReal_mul,add_mul,add_right_inj,← mul_assoc,
    mul_left_inj' Complex.I_ne_zero]
  change (m:ℂ)*((2*π:ℝ):ℂ) = n*(2*(π:ℂ)) ↔ _
  rw [← Complex.ofReal_mul,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.ofReal_inj,
    mul_left_inj' PhysicalModes.period_pos.ne']

theorem Gauge.integer (p : Gauge D) (u : a ∈ J) : ∃ n : ℤ, rotation D a = (n:ℝ) := by
  have d := Flow.joint_smooth_space_slice (f := D.position) D.joint_smooth u
  have k := Flow.tangent_periodic d (D.periodic a u) 0
  rw [p.per,p.lift u u,p.lift u u,p.jump u u] at k
  exact (direction_return _ _).mp k

theorem Gauge.conserve (p : Gauge D) (u : a ∈ J) (i : t ∈ J) :
    rotation D t = rotation D a := by
  have s := MaterialAngle.angle_jump D p.conn u i (argument D a) 0
  have k := MaterialAngle.angle_jump D p.conn i i (argument D t) 0
  unfold MaterialAngle.angle at s k
  unfold rotation
  congr 1
  linarith

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.integer
#print axioms MigrationGeometry.Carrier.Winding.Gauge.conserve
