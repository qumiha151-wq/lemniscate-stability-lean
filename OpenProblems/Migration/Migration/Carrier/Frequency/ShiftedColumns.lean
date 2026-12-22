import Migration.Carrier.Frequency.SmallShift

/-! # Build the compact diagonal and the preconditioned lower-order term from their columns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

def diagonalVec (ξ L : ℝ) (n : ℤ) : CellSpace := (invDiag ξ L n : ℂ) • modes n

def perturbVec (U V : ℤ → ℂ) (ξ L : ℝ) (n : ℤ) : CellSpace :=
  (invDiag ξ L n : ℂ) • colVec U V ξ n

def diagonal (ξ L : ℝ) := columns modes (diagonalVec ξ L)
def perturb (U V : ℤ → ℂ) (ξ L : ℝ) := columns modes (perturbVec U V ξ L)

theorem diag_sum (h : |ξ| ≤ 1) (l : 1 ≤ L) :
    Summable (fun n => ‖diagonalVec ξ L n‖) := by
  apply (loss_sum h l).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [diagonalVec,norm_smul,modes.orthonormal.norm_eq_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (invDiag_pos l _ _).le]
  exact diag_loss l ξ n

theorem diag_basis (h : |ξ| ≤ 1) (l : 1 ≤ L) (n : ℤ) :
    diagonal ξ L (modes n) = (invDiag ξ L n : ℂ) • modes n :=
  column_basis modes (diag_sum h l) n

theorem diag_compact (h : |ξ| ≤ 1) (l : 1 ≤ L) :
    IsCompactOperator (diagonal ξ L) := compact_columns modes (diag_sum h l)

namespace RegularMatrix
variable (a : RegularMatrix U V) (h : |ξ| ≤ 1) (l : 1 ≤ L)
include a l

theorem perturb_entry (ξ : ℝ) (n : ℤ) :
    ‖perturbVec U V ξ L n‖ ≤ weightLoss ξ L n * mass U V := by
  rw [perturbVec,norm_smul,Complex.norm_real,Real.norm_of_nonneg (invDiag_pos l _ _).le,
    weightLoss,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.column_norm ξ n) (invDiag_pos l _ _).le

include h

theorem perturb_sum : Summable (fun n => ‖perturbVec U V ξ L n‖) :=
  ((loss_sum h l).mul_right (mass U V)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (a.perturb_entry l ξ)

theorem perturb_basis (n : ℤ) :
    perturb U V ξ L (modes n) = (invDiag ξ L n : ℂ) • colVec U V ξ n :=
  column_basis modes (a.perturb_sum h l) n

theorem perturb_norm :
    ‖perturb U V ξ L‖ ≤ (∑' n, weightLoss ξ L n) * mass U V := by
  rw [← tsum_mul_right]
  exact (columns_norm modes (a.perturb_sum h l)).trans
    ((a.perturb_sum h l).tsum_le_tsum (a.perturb_entry l ξ) ((loss_sum h l).mul_right _))

end RegularMatrix

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.diag_compact
#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.perturb_basis
#print axioms MigrationGeometry.Carrier.Frequency.RegularMatrix.perturb_norm
