import Migration.Carrier.PhaseLinear.PhaseSystem

/-! # The tangent frame diagonalizes the true two-by-two phase system -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

namespace Tangent
variable (D : Tangent)

theorem eigen (t x : ℝ) (j : Bool) :
    act D.system.A t x (act D.multiply.mat t x (pair (axis j))) =
      pair ((Macro.sign j * D.c (t,x)) • (D.Z.atTime t x * axis j)) := by
  rw [D.multiplied,D.principal_apply,phase_axis (D.nz t x),c_at]

theorem diagonal (k : Rate D.c a b d) : (D.frame k).Diagonalizes D.system := by
  apply Frame.of_columns (fun t _ => D.cancel k t)
  intro t _ x i j
  change (D.system.A i false).atTime t x * (D.multiply.mat false j).atTime t x +
        (D.system.A i true).atTime t x * (D.multiply.mat true j).atTime t x =
      (D.multiply.mat i j).atTime t x * ((Macro.sign j : ℂ) * D.c (t,x))
  simp only [← act_axis D.multiply.mat t x _ j]
  change act D.system.A t x (act D.multiply.mat t x (pair (axis j))) i = _
  rw [D.eigen,D.multiplied,pair_real,Complex.ofReal_mul,mul_comm]

theorem inverse (l : a < b) :
    ∃ (G : Solver D.system a b) (C : ℝ), 0 ≤ C ∧ G.Bounds C := by
  obtain ⟨_,k⟩ := D.rate a b
  exact (D.diagonal k).free_estimates l

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.eigen
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.diagonal
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.inverse
