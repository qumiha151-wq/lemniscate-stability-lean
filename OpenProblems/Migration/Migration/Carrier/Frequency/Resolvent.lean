import Migration.Carrier.Frequency.ShiftEquiv

/-! # The compact inverse acts on the shifted matrix columns and has trivial kernel -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}

theorem diag_inner {L : ℝ} (h : |ξ| ≤ 1) (l : 1 ≤ L) (x : CellSpace) (n : ℤ) :
    inner ℂ (modes n) (diagonal ξ L x) = (invDiag ξ L n : ℂ) * inner ℂ (modes n) x := by
  apply basis_coeff modes (z := fun m => (invDiag ξ L m : ℂ) * inner ℂ (modes m) x)
  apply (columns_apply modes (diag_sum h l) x).congr_fun
  intro m
  rw [diagonalVec,smul_smul,mul_comm (invDiag ξ L m : ℂ)]

theorem diag_injective {L : ℝ} (h : |ξ| ≤ 1) (l : 1 ≤ L) :
    Function.Injective (diagonal ξ L) := by
  intro x y e
  apply basis_ext modes
  intro n
  have d : (invDiag ξ L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (invDiag_pos l _ _).ne'
  apply mul_left_cancel₀ d
  rw [← diag_inner h l,← diag_inner h l,e]

namespace Shift
variable (q : Shift U V ξ)

def S : CellSpace →L[ℂ] CellSpace :=
  (diagonal ξ q.L).comp q.A.symm.toContinuousLinearMap

theorem compact : IsCompactOperator q.S :=
  (diag_compact q.phase_bound q.large).comp_clm _

theorem injective : Function.Injective q.S :=
  (diag_injective q.phase_bound q.large).comp q.A.symm.injective

theorem cancel (x : CellSpace) : q.S (q.A x) = diagonal ξ q.L x := by
  change diagonal ξ q.L (q.A.symm (q.A x)) = _
  rw [q.A.symm_apply_apply]

theorem column (n : ℤ) : q.S (q.A (modes n)) = (invDiag ξ q.L n : ℂ) • modes n := by
  rw [q.cancel,diag_basis q.phase_bound q.large]
end Shift

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.diag_injective
#print axioms MigrationGeometry.Carrier.Frequency.Shift.compact
#print axioms MigrationGeometry.Carrier.Frequency.Shift.injective
#print axioms MigrationGeometry.Carrier.Frequency.Shift.column
