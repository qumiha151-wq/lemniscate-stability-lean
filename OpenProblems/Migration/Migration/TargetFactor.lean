import Migration.TargetIntegers
import Migration.TargetPhase

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def reverseModel := trialPrimitive 144 52 conjTan
def reverseFactor := trialPrimitive 20 52 conjFac

theorem reverse_diff : Differentiable ℝ reverseFactor :=
  fun x => (trial_deriv 20 52 conjFac x).differentiableAt

private theorem derivative_20 (t : Table) (x : ℝ) :
    evalAt (-20) (angularDerivative 20 t) x = t.dsignal (-20) x := eval_derivative 20 t x

theorem cap_residual (x : ℝ) :
    -((model x+reverseModel x)/2) +
      (deriv factor x*reverseFactor x + factor x*deriv reverseFactor x) =
    capRes.signal (-144) x/(2:ℂ)^104 := by
  have h := eval_zero cap_zero (-144) x
  simp only [capPair,eval_add,eval_neg,
    eval_shift (show (-144:ℤ)+(104:ℕ)= -40 by decide),eval_scale,
    eval_mul (show (-40:ℤ)= -20+ -20 by decide),eval_asPair,
    derivative_20,Int.cast_neg,Int.cast_pow,Int.cast_ofNat] at h
  rw [model,reverseModel,factor,reverseFactor,(trial_deriv 20 52 fac x).deriv,
    (trial_deriv 20 52 conjFac x).deriv]
  unfold trialPrimitive
  linear_combination h/(2:ℂ)^104

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem reflect_model :
    conjTan.rows (-144) = ((tan.rows (-144)).map reflectRow).reverse := by decide +kernel
private theorem reflect_factor :
    conjFac.rows (-20) = ((fac.rows (-20)).map reflectRow).reverse := by decide +kernel

theorem reverse_model (x : ℝ) : reverseModel x = star (model x) := by
  change conjTan.signal (-144) x/(2:ℂ)^52=_
  rw [reflect_signal reflect_model]
  simp [model,trialPrimitive]

theorem reverse_factor (x : ℝ) : reverseFactor x = star (factor x) := by
  change conjFac.signal (-20) x/(2:ℂ)^52=_
  rw [reflect_signal reflect_factor]
  simp [factor,trialPrimitive]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.cap_residual
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.reverse_model
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.reverse_factor
