import SolitonClassification.Sheets.HalfIntegral

/-! # The two possible launches at curvature zeros have equal half-wave means -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def Zero (θ : ℝ) := atPhase U θ=0

theorem origin_zero : Zero (-crest) := by
  simp [Zero,U,at_scale,at_m,M,BernoulliGeometry.angle_zero,BernoulliGeometry.height]

theorem Zero.next {θ : ℝ} (h : Zero θ) : Zero (θ+span) := by
  rw [Zero,span,←flip_at,flip_U,at_neg,h,neg_zero]

variable {θ : ℝ} (h : Zero θ)
include h

theorem Zero.shape : halfMean θ Selected.u=γ ∧ halfMean θ vW=0 := by
  refine ⟨half_constant r_d ?_,half_diff U_d (h.next.trans h.symm)⟩
  rw [span,←flip_at,flip_r]

theorem Zero.body (x y : ℝ) :
    halfMean θ (X₁ x y)=γ+(x^2-y^2)/3 ∧ halfMean θ (X₂ x y)=2*x*y/3 := by
  have e : atPhase r (θ+span)=atPhase r θ := by rw [span,←flip_at,flip_r]
  have f : atPhase G (θ+span)=atPhase G θ := by rw [span,←flip_at,flip_G]
  refine ⟨half_constant (H₁_d x y) ?_,half_constant (H₂_d x y) ?_⟩ <;>
    simp only [H₁,H₂,at_add,at_sub,at_mul,at_scale,at_neg,show atPhase U θ=0 from h,show atPhase U (θ+span)=0 from h.next,e,f,zero_mul]

theorem Zero.spin (x y : ℝ) :
    halfMean θ (W x y)=2*x/3 ∧ halfMean θ (B₂ x y)= -2*y/3 := by
  have e : atPhase G (θ+span)=atPhase G θ := by rw [span,←flip_at,flip_G]
  have a := half_diff (θ:=θ) (fast_d x y) (by
    simp only [fast,at_scale,at_mul,show atPhase U θ=0 from h,show atPhase U (θ+span)=0 from h.next,zero_mul])
  rw [map_sub,sub_eq_zero] at a
  rw [a]
  refine ⟨half_constant (H₃_d x y) ?_,half_constant (H₄_d x y) ?_⟩ <;>
    simp only [H₃,H₄,at_add,at_sub,at_mul,at_scale,show atPhase U θ=0 from h,show atPhase U (θ+span)=0 from h.next,e,zero_mul]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Zero.spin
