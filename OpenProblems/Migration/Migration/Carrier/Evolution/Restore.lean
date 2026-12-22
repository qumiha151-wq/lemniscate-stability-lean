import Migration.Carrier.Evolution.AcrossSeries
import Migration.Carrier.Frequency.PeriodicProjection

/-! # Return from the spectral basis to the Fourier coefficients of the fast variable -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def restore (x : ℤ → D.I → E) (n : ℤ) := synth ξ D.F (x n)

theorem coefficient_le (i : D.I) (l : ℤ) : ‖cf ξ (D.F i) l‖ ≤ 1 := by
  rw [D.mode]
  exact (norm_inner_le_norm _ _).trans (by
    rw [modes.orthonormal.norm_eq_one,D.b.orthonormal.norm_eq_one,one_mul])

variable [CompleteSpace E] {x : ℤ → D.I → E}

theorem restore_sum (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x) (n l : ℤ) :
    HasSum (fun i => cf ξ (D.F i) l • x n i) (restore D x n l) :=
  ((D.system.synthesis p (s.row n)).1 l).hasSum

theorem restore_bound (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x) :
    Mixed wt k wt j (restore D x) ∧
    mixedNorm wt k wt j (restore D x) ≤
      cellCost jacU jacV j * mixedNorm wt k (eig ∘ D.μ) j x :=
  s.bound (fun i => (wt_pos i).le) (fun i => (wt_pos i).le)
    (fun _ u => (D.system.synthesis p u).2)

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_bound
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_sum
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.coefficient_le
