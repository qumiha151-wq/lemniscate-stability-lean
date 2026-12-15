import Migration.DirectPeriod

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {f : ℝ → ℝ}

/-- Integrate against a centered ramp over just one period. The constant
part of the stress cancels between the two ends of a quadratic primitive. -/
theorem centered_ramp (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic (stress f) (period/2)) (x : ℝ) :
    period/2 * (integralStress f x - average (integralStress f)) =
    ∫ y in x..(x+period/2), (y-x-period/4) * stress f y := by
  let h := fun y => y-x-period/4
  let F := integralStress f
  let b := average (stress f)
  have cf : Continuous F := integralStress_cont sm
  have pf : Function.Periodic F (period/2) := primitive_period sm per
  have c : Continuous (stress f) := continuous_stress (sm.of_le (by decide))
  have ch : Continuous h := (continuous_id'.sub continuous_const).sub continuous_const
  have cr : Continuous (fun y => h y * stress f y) := ch.mul c
  have d (y : ℝ) : HasDerivAt (fun u => h u*F u + b/2*(h u)^2)
      (F y + h y*stress f y) y := by
    have dh : HasDerivAt h 1 y := ((hasDerivAt_id' y).sub_const x).sub_const (period/4)
    apply ((dh.mul (integralStress_deriv sm y)).add ((dh.pow 2).const_mul (b/2))).congr_deriv
    simp only [F,b,Nat.reduceSub,pow_one]
    push_cast
    ring
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+period/2)
    (fun y _ => d y) ((cf.add (ch.mul c)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (cf.intervalIntegrable ..) (cr.intervalIntegrable ..),
    small_period pf cf, pf x, show h (x+period/2)=period/4 by unfold h; ring,
    show h x = -(period/4) by unfold h; ring] at z
  change period/2*(F x-average F) = ∫ y in x..(x+period/2), h y*stress f y
  rw [average,mul_sub,show period/2*((∫ y in (0:ℝ)..period, F y)/period) =
      (∫ y in (0:ℝ)..period, F y)/2 by field_simp [period_pos.ne']]
  linarith only [z]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.centered_ramp
