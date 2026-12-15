import Migration.TargetOrigin
import Migration.TargetIntegers

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem derivative_144 (x : ℝ) :
    evalAt (-144) (angularDerivative 144 tan) x = tan.dsignal (-144) x :=
  eval_derivative 144 tan x

theorem tangent_residual (x : ℝ) :
    deriv model x - Complex.I*((deriv wave x:ℝ):ℂ)*model x =
    odeRes.signal (-644) x/(2:ℂ)^141 := by
  have h := eval_zero ode_zero (-644) x
  simp only [odePair,eval_add,eval_neg,
    eval_shift (show (-644:ℤ)+(500:ℕ)= -144 by decide),eval_scale,
    eval_mul (show (-644:ℤ)= -500+ -144 by decide),wave_symbol,eval_asPair,
    derivative_144,Int.cast_pow,Int.cast_ofNat] at h
  rw [model,(trial_deriv ..).deriv,trialPrimitive]
  linear_combination h/(2:ℂ)^141

theorem verified : Seed.Fits wave model := by
  refine ⟨wave_smooth.differentiable (by simp),model_diff,initial_distance,fun x _ => ?_⟩
  rw [tangent_residual]
  exact Seed.residual_small odeRes (-644) 8 141 ode_bound x

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.tangent_residual
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.verified
