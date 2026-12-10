import Migration.RestartFieldInversion
import Migration.RestartFieldAngular

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

/-- Project the nonlinear forcing of a supplied continuous periodic angle.
The coefficient path enters only through its weighted Fourier data. -/
theorem coeff_rhs_of_angle (x:Spectrum h) (t:Icc (0:ℝ) h) (g p:ℝ→ℂ)
    (cg:Continuous g) (pg:Function.Periodic g period)
    (weighted:∀n:ℤ,x n t=(1+(n:ℝ)^2) • fourierCoeffOn period_pos g n)
    (dp:∀s,HasDerivAt p ((deriv (deriv g) s)^2-(deriv g s)^4/2-
      spaceMean (fun y=>(deriv (deriv g) y)^2-(deriv g y)^4/2)) s)
    (zeroMean:spaceMean p=0) (n:ℤ) :
    fourierCoeffOn period_pos (fun s=> -(5/2:ℂ)*(deriv g s)^2*deriv (deriv g) s+deriv g s*p s) n=
      angleRhs x n t := by
  have eqn:=angle_of_weighted_coeff x t g cg pg weighted
  rw [eqn] at dp ⊢
  exact coeff_physical_rhs x t p n dp zeroMean

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.coeff_rhs_of_angle
