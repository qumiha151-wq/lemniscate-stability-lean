import Migration.SeedIntegers
import Migration.SeedPhase

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def reverseModel := trialPrimitive 704 52 conjTan
def reverseFactor := trialPrimitive 224 52 conjFac

theorem reverse_diff : Differentiable ℝ reverseFactor :=
  fun x => (trial_deriv 224 52 conjFac x).differentiableAt

private theorem derivative_224 (t : Table) (x : ℝ) :
    evalAt (-224) (angularDerivative 224 t) x = t.dsignal (-224) x := eval_derivative 224 t x

theorem cap_residual (x : ℝ) :
    (model x+reverseModel x)/2 +
      (deriv factor x*reverseFactor x + factor x*deriv reverseFactor x) =
    capRes.signal (-704) x/(2:ℂ)^104 := by
  have h := eval_zero cap_zero (-704) x
  simp only [capPair,eval_add,eval_neg,
    eval_shift (show (-704:ℤ)+(256:ℕ)= -448 by decide),eval_scale,
    eval_mul (show (-448:ℤ)= -224+ -224 by decide),eval_asPair,
    derivative_224,Int.cast_pow,Int.cast_ofNat] at h
  rw [model,reverseModel,factor,reverseFactor,(trial_deriv 224 52 fac x).deriv,
    (trial_deriv 224 52 conjFac x).deriv]
  unfold trialPrimitive
  linear_combination h/(2:ℂ)^104

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem reflect_model :
    conjTan.rows (-704) = ((tan.rows (-704)).map reflectRow).reverse := by decide +kernel
private theorem reflect_factor :
    conjFac.rows (-224) = ((fac.rows (-224)).map reflectRow).reverse := by decide +kernel

theorem reverse_model (x : ℝ) : reverseModel x = star (model x) := by
  change conjTan.signal (-704) x/(2:ℂ)^52=_
  rw [reflect_signal reflect_model]
  simp [model,trialPrimitive]

theorem reverse_factor (x : ℝ) : reverseFactor x = star (factor x) := by
  change conjFac.signal (-224) x/(2:ℂ)^52=_
  rw [reflect_signal reflect_factor]
  simp [factor,trialPrimitive]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.cap_residual
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.reverse_model
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.reverse_factor
