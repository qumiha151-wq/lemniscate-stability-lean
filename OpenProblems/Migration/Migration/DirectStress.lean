import Migration.DirectCenter

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {f : ℝ → ℝ}

def stressMass (f : ℝ → ℝ) := 2*jetEn 2 f - period*logRate f

theorem stress_bound (sm : ContDiff ℝ ∞ f)
    (p : Function.Periodic (stress f) (period/2))
    (w : Function.Periodic (fun x => (iteratedDeriv 2 f x)^2) (period/2)) (x : ℝ) :
    |integralStress f x-average (integralStress f)| ≤ stressMass f / 4 := by
  let S := fun y => 2*(iteratedDeriv 2 f y)^2-stress f y
  have ps : Function.Periodic S (period/2) := by
    intro y
    unfold S
    rw [p y]
    exact congrArg (fun v => 2*v-stress f y) (w y)
  have major (y : ℝ) : |stress f y| ≤ S y := by
    unfold S stress
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (iteratedDeriv 2 f y)]
    · linarith only [show 0 ≤ iteratedDeriv 1 f y ^ 4 by positivity]
  have c : Continuous (stress f) := continuous_stress (sm.of_le (by decide))
  have cw : Continuous (fun y => 2*(iteratedDeriv 2 f y)^2) :=
    continuous_const.mul ((smooth_jet sm 2).pow 2)
  have cs : Continuous S := cw.sub c
  have s : (∫ y in (0:ℝ)..period, S y) = stressMass f := by
    unfold S stressMass logRate average jetEn
    rw [intervalIntegral.integral_sub (cw.intervalIntegrable ..) (c.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,mul_div_cancel₀ _ period_pos.ne']
  have m : Continuous (fun y => (y-x-period/4)*stress f y) :=
    ((continuous_id'.sub continuous_const).sub continuous_const).mul c
  have po := period_pos
  have hp : x ≤ x+period/2 := le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ (half_pos po)
  rw [←abs_of_pos (half_pos po),←abs_mul,centered_ramp sm p x,abs_of_pos (half_pos po)]
  apply (intervalIntegral.abs_integral_le_integral_abs hp).trans
  calc
    _ ≤ ∫ y in x..(x+period/2), period/4*S y := by
      apply intervalIntegral.integral_mono_on hp (m.abs.intervalIntegrable ..)
        ((continuous_const.mul cs).intervalIntegrable ..)
      intro y hy
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hy.1,po],by linarith only [hy.2]⟩)
        (major y) (abs_nonneg _) (by positivity)
    _ = _ := by rw [intervalIntegral.integral_const_mul,small_period ps cs,s]; ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.stress_bound
