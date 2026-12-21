import Migration.Carrier.MovingNormalFrame

/-! # Compute the four spatial inputs of the normal test at a moving amplitude -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable (V : Jet) (x : ℝ)
variable {Z : ℝ → ℂ} (d : ContDiff ℝ ∞ Z)
include d

theorem dressed_one : deriv (frame (dressed Z V)) x =
    Z x * one V x + deriv Z x * (ratio V x + I₁ V x) +
      deriv (deriv Z) x * I₀ V x := by
  refine (congrArg (fun f : ℝ → ℂ => deriv f x) (funext fun s => dressed_frame V s d)).trans ?_
  have j := ((fast d x).mul (ratio_d V x)).add
    ((fast (smooth_deriv d) x).mul (I₀_d V x))
  refine j.deriv.trans ?_
  ring

theorem dressed_two : deriv (deriv (frame (dressed Z V))) x =
    Z x * two V x + deriv Z x * (2*one V x + I₂ V x) +
      deriv (deriv Z) x * (ratio V x + 2*I₁ V x) +
        deriv (deriv (deriv Z)) x * I₀ V x := by
  refine (congrArg (fun f : ℝ → ℂ => deriv f x) (funext fun s => dressed_one V s d)).trans ?_
  have j := (((fast d x).mul (one_d V x)).add
    ((fast (smooth_deriv d) x).mul ((ratio_d V x).add (I₁_d V x)))).add
      ((fast (smooth_deriv (smooth_deriv d)) x).mul (I₀_d V x))
  refine j.deriv.trans ?_
  simp only [Pi.add_apply]
  ring

theorem dressed_three : deriv (deriv (deriv (frame (dressed Z V)))) x =
    Z x * three V x + deriv Z x * (3*two V x + I₃ V x) +
      deriv (deriv Z) x * (3*one V x + 3*I₂ V x) +
        deriv (deriv (deriv Z)) x * (ratio V x + 3*I₁ V x) +
          deriv (deriv (deriv (deriv Z))) x * I₀ V x := by
  refine (congrArg (fun f : ℝ → ℂ => deriv f x) (funext fun s => dressed_two V s d)).trans ?_
  have j := ((((fast d x).mul (two_d V x)).add
    ((fast (smooth_deriv d) x).mul (((one_d V x).const_mul 2).add (I₂_d V x)))).add
      ((fast (smooth_deriv (smooth_deriv d)) x).mul
        ((ratio_d V x).add ((I₁_d V x).const_mul 2)))).add
        ((fast (smooth_deriv (smooth_deriv (smooth_deriv d))) x).mul (I₀_d V x))
  refine j.deriv.trans ?_
  simp only [Pi.add_apply]
  ring

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.dressed_one
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.dressed_two
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.dressed_three
