import Migration.Carrier.LiftFrame

/-! # Reuse the fast-slow product rule at unit step to compute all higher fields -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {U : ℝ → ℂ} (d : ContDiff ℝ ∞ U)
include d

theorem lift_one :
    deriv (frame (liftU U)) =
      fun x => (deriv (deriv U) x + row₁ 1 (drive U) x x)/drift := by
  rw [lift_frame d]
  funext x
  have j := row₀_d (drive_smooth d) 1 x
  simp only [one_mul] at j
  exact (((fast (smooth_deriv d) x).add j).div_const (drift:ℂ)).deriv

theorem lift_two :
    deriv (deriv (frame (liftU U))) =
      fun x => (drive U x + row₂ 1 (drive U) x x)/drift := by
  rw [lift_one d]
  funext x
  have j := row₁_d (drive_smooth d) 1 x
  simp only [one_mul] at j
  exact (((fast (smooth_deriv (smooth_deriv d)) x).add j).div_const (drift:ℂ)).deriv

theorem lift_three :
    deriv (deriv (deriv (frame (liftU U)))) =
      fun x => (deriv (drive U) x + row₃ 1 (drive U) x x)/drift := by
  rw [lift_two d]
  funext x
  have j := row₂_d (drive_smooth d) 1 x
  simp only [one_mul] at j
  exact (((fast (drive_smooth d) x).add j).div_const (drift:ℂ)).deriv

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_one
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_two
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_three
