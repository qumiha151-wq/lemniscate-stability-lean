import Migration.FactorProfile
import Migration.FactorRoute

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate ExactInitial.Packed
namespace Fejer


/-- A uniform shape estimate on the whole terminal reference curve.
No grid, flow or numerical envelope is a hypothesis of this statement. -/
theorem terminal_height (x : ℝ) : centeredProfile endAngle x ≤ 88598/1000000 :=
  centered_bound end_continuous end_periodic positive certificate_periodic
    (fun u => (certificate_deriv u).differentiableAt) fit square_mean x

/-- The unrotated real lift of the terminal tangent. -/
def archivedAngle (x : ℝ) := endAngle x - Real.pi

theorem opposite (x : ℝ) : centeredProfile archivedAngle x = -centeredProfile endAngle x := by
  have h (y : ℝ) : direction (archivedAngle y) = -direction (endAngle y) := by
    have e : direction (endAngle y) = -direction (archivedAngle y) := by
      calc
        _ = direction (archivedAngle y + Real.pi) := by rw [archivedAngle,sub_add_cancel]
        _ = _ := by simp [direction,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    rw [e,neg_neg]
  have v (y : ℝ) : verticalProfile archivedAngle y = -verticalProfile endAngle y := by
    simp only [verticalProfile,h,Complex.neg_im,intervalIntegral.integral_neg]
    ring
  simp only [centeredProfile,v,intervalIntegral.integral_neg]
  ring

theorem archived_minimum (x : ℝ) : -(88598/1000000) ≤ centeredProfile archivedAngle x := by
  rw [opposite]
  exact neg_le_neg (terminal_height x)

/-- The remaining physical inputs are a lower bound on the original
vertical centre and an upper bound on the reference scale. -/
theorem scaled_height {c ρ : ℝ} (centre : 104691/100000 ≤ c) (hr : 0 ≤ ρ)
    (cap : ρ ≤ 919711/100000) (x : ℝ) :
    232064/1000000 < c + ρ * centeredProfile archivedAngle x := by
  have h := mul_le_mul_of_nonneg_left (archived_minimum x) hr
  linarith only [centre,cap,h]

theorem explicit_height (x : ℝ) :
    232064/1000000 < 104691/100000 + (919711/100000)*centeredProfile archivedAngle x :=
  scaled_height le_rfl (by norm_num) le_rfl x

end Fejer

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.terminal_height
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.opposite
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.archived_minimum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.scaled_height
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.explicit_height
