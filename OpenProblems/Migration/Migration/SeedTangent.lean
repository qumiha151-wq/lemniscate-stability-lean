import Migration.SeedOrigin
import Migration.SeedIntegers

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem derivative_704 (x : ℝ) :
    evalAt (-704) (angularDerivative 704 tan) x = tan.dsignal (-704) x :=
  eval_derivative 704 tan x

theorem tangent_residual (x : ℝ) :
    deriv model x - Complex.I*((deriv wave x:ℝ):ℂ)*model x =
    odeRes.signal (-1204) x/(2:ℂ)^141 := by
  have h := eval_zero ode_zero (-1204) x
  simp only [odePair,eval_add,eval_neg,
    eval_shift (show (-1204:ℤ)+(500:ℕ)= -704 by decide),eval_scale,
    eval_mul (show (-1204:ℤ)= -500+ -704 by decide),wave_symbol,eval_asPair,
    derivative_704,Int.cast_pow,Int.cast_ofNat] at h
  rw [model,(trial_deriv ..).deriv,trialPrimitive]
  linear_combination h/(2:ℂ)^141

theorem residual_small (r : Table) (j : ℤ) (a b : ℕ)
    (h : r.mass * 10^a ≤ 2^b) (x : ℝ) : ‖r.signal j x / (2:ℂ)^b‖ ≤ 1/10^a := by
  rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (r.signal_norm_le j x) (by positivity)).trans
    (by exact_mod_cast h)

theorem verified : Fits wave model := by
  refine ⟨wave_smooth.differentiable (by simp),model_diff,initial_distance,fun x _ => ?_⟩
  rw [tangent_residual]
  exact residual_small odeRes (-1204) 8 141 ode_bound x

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.tangent_residual
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.residual_small
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.verified
