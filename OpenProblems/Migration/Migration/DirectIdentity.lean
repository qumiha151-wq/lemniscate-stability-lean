import Migration.GaugeFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open NormalJacobi
/-- The sole scalar potential left by the square with coefficient
5u²/4+d. The mixed term cancels for every value of d. -/
def potential (d u t j : ℝ) := 5/16*u^4 + 5/2*d*u^2 + d^2 - t^2/2 - u*j

theorem square_identity (d u t j x y z : ℝ) :
    reducedForm u t x y z =
      (potential d u t j)*x^2 - 2*d*y^2 - (z+(5/4*u^2+d)*x)^2 +
        quadraticRate 0 (5/4*u^2+d) (u*t) 0 (5/2*u*t) (t^2+u*j) x y z := by
  unfold reducedForm potential quadraticRate
  ring

theorem diagonal (d u t j : ℝ) :
    m00 u t (t^2+u*j) (5/4*u^2+d) = 1-potential d u t j ∧
    m01 u t (5/2*u*t) (u*t) (5/4*u^2+d) 0 = 0 ∧
    m11 u 0 (5/4*u^2+d) 0 = 2*d := by
  unfold m00 m01 m11 potential
  exact ⟨by ring,by ring,by ring⟩

theorem box_potential {u t j : ℝ} (hu : |u| ≤ 1) (hj : |j| ≤ 27/40) :
    potential (1/500) u t j ≤ 249/250 := by
  have u2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have u4 := pow_le_pow_left₀ (abs_nonneg _) hu 4
  rw [sq_abs] at u2
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,←pow_mul,show 2*2=(4:ℕ) by decide] at u4
  have b : |u*j| ≤ 1*(27/40) := by
    rw [abs_mul]
    exact mul_le_mul hu hj (abs_nonneg _) zero_le_one
  unfold potential
  linarith only [u2,u4,(abs_le.mp b).1,sq_nonneg t]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.square_identity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.diagonal
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.box_potential
