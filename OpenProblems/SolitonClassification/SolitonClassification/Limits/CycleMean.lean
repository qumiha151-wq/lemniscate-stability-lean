import SolitonClassification.Limits.CycleSpace

/-! # Continuous averaging over one phase turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def areaL : Wave →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0:ℝ)..cycle, atPhase f t
  map_add' f g := intervalIntegral.integral_add ((at_c f).intervalIntegrable _ _)
    ((at_c g).intervalIntegrable _ _)
  map_smul' c f := intervalIntegral.integral_smul c (atPhase f)

theorem area_bound (f : Wave) : ‖areaL f‖≤cycle*‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=cycle)
    (fun t _ => at_bound f t)
  rwa [sub_zero,abs_of_pos cycle_pos,mul_comm] at h

def avg := cycle⁻¹ • areaL.mkContinuous cycle area_bound

theorem avg_eq (f : Wave) :
    avg f=(∫ t in (0:ℝ)..cycle, atPhase f t)/cycle := by
  rw [div_eq_inv_mul];rfl

theorem avg_bound (f : Wave) : ‖avg f‖≤‖f‖ := by
  rw [avg_eq,norm_div,Real.norm_of_nonneg cycle_pos.le,
    div_le_iff₀ cycle_pos,mul_comm]
  exact area_bound f

theorem avg_const (c : ℝ) : avg (c • (1:Wave))=c := by
  rw [avg_eq]
  change (∫ _ in (0:ℝ)..cycle, c*(1:ℝ))/cycle=c
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,mul_comm,
    mul_div_cancel_right₀ _ cycle_pos.ne']

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.avg_eq
#print axioms ClosedSimilarity.Limits.Branch.avg_bound
