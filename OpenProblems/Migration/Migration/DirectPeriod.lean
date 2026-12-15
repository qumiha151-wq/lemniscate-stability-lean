import Migration.DirectIdentity

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {f : ℝ → ℝ}

theorem small_period (p : Function.Periodic f (period/2)) (cf : Continuous f) (x : ℝ) :
    (∫ y in x..(x+period/2), f y) = (∫ y in (0:ℝ)..period, f y)/2 := by
  rw [p.intervalIntegral_add_eq x 0,zero_add]
  have z := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable 0 (period/2)) (cf.intervalIntegrable _ period)
  have eq := p.intervalIntegral_add_eq (period/2) 0
  rw [add_halves,zero_add] at eq
  linarith only [z,eq]

theorem primitive_period (sm : ContDiff ℝ ∞ f)
    (p : Function.Periodic (stress f) (period/2)) :
    Function.Periodic (integralStress f) (period/2) := by
  intro x
  have c : Continuous (stress f) := continuous_stress (sm.of_le (by decide))
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+period/2)
    (fun y _ => integralStress_deriv sm y) ((c.sub continuous_const).intervalIntegrable ..)
  apply sub_eq_zero.mp
  rw [← z,intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
    small_period p c,intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,average]
  field_simp [period_pos.ne']
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.small_period
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.primitive_period
