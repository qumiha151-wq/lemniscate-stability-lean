import LengthGrowth.ActualFlow.RowsEnergy
import LengthGrowth.ActualFlow.RowsParts
import LengthGrowth.ActualFlow.RowsScalar
import LengthGrowth.ActualFlow.RowsTerms
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 750000

theorem domain_ibp (d : D) : IBP d := by_parts d

theorem estimates {z : ℂ} (hz : -(1/4) ≤ z.re) (d : D) :
    ‖d.val 0‖ ≤ 16/3*‖pencil (farL 0) z d‖ ∧
    ‖d.val 1‖ ≤ 61/10*‖pencil (farL 0) z d‖ ∧
    (1+‖z‖)*‖d.val 0‖ ≤ 10*‖pencil (farL 0) z d‖ ∧
    scale z * lower d ≤ 40*‖pencil (farL 0) z d‖ ∧
    ‖d.val 2‖ ≤ 17*‖pencil (farL 0) z d‖ := by
  have k := norm_inner_le_norm (𝕜 := ℂ) (d.val 0) (pencil (farL 0) z d)
  rw [energy_identity z d (domain_ibp d)] at k
  have h : ‖d.val 2‖ ≤ ‖d.val 2 + (5/4:ℂ) • d.val 0‖ + 5/4*‖d.val 0‖ := by
    have h := norm_sub_le (d.val 2 + (5/4:ℂ) • d.val 0) ((5/4:ℂ) • d.val 0)
    rw [add_sub_cancel_right,norm_smul] at h
    norm_num at h
    exact h
  exact ⟨(energy_scalar hz (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) k).2.1,
    derivative_scalar hz (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      k (first_estimate d (domain_ibp d)) h⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.estimates
