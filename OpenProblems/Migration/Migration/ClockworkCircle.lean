import Migration.ClockworkPhase
import Migration.ClockworkRegular

open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow PhysicalModes

theorem circle_bound (f : ℝ → ℝ) (pf : Function.Periodic f period) {c : ℝ}
    (h : ∀ x ∈ Icc 0 period, |f x| ≤ c) (x : ℝ) : |f x| ≤ c := by
  obtain ⟨y, hy, eq⟩ := pf.exists_mem_Ico₀ period_pos x
  rw [eq]
  exact h y (Ico_subset_Icc_self hy)

theorem profile_periodic {Y : ℝ → ℂ} (sm : ContDiff ℝ ∞ Y)
    (reg : ∀ x, deriv Y x ≠ 0) (per : Function.Periodic Y period)
    {u : ℝ → ℝ} (pu : Function.Periodic u period) (σ θ : ℝ) :
    Function.Periodic (fun x => σ * curvature Y x - u (x+θ)) period ∧
    Function.Periodic (fun x => σ^3 * curvatureSecond Y x) period := by
  constructor
  · intro x
    change σ * curvature Y (x + period) - u (x + period + θ) = σ * curvature Y x - u (x + θ)
    rw [curvature_periodic sm reg per x, add_right_comm x period θ, pu (x+θ)]
  · intro x
    exact congrArg (fun v : ℝ => σ^3*v) (curvatureSecond_periodic sm reg per x)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.circle_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.profile_periodic
