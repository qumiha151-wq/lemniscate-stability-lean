import SolitonClassification.Sheets.PhysicalCrossing

/-! # Average a wave on one prescribed half period -/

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
def span := cycle/2

theorem span_pos : 0<span := _root_.half_pos cycle_pos

def halfMean (θ : ℝ) : Wave →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0:ℝ)..1, atPhase f (span*t+θ)
  map_add' f g := by
    have h (z : Wave) := (localSampler θ span).regular ⊤ _ (continuous_const (y:=z))
    exact intervalIntegral.integral_add ((h f).intervalIntegrable _ _) ((h g).intervalIntegrable _ _)
  map_smul' a f := intervalIntegral.integral_smul a (fun t => atPhase f (span*t+θ))

theorem half_diff {f g : Wave} {θ : ℝ} (d : Diff f g)
    (h : atPhase f (θ+span)=atPhase f θ) : halfMean θ g=0 := by
  have k (t) : HasDerivAt (fun s => atPhase f (span*s+θ))
      ((√2*span)*atPhase g (span*t+θ)) t := by
    apply ((d (span*t+θ)).comp t (((hasDerivAt_id' t).const_mul span).add_const θ)).congr_deriv
    ring
  have l : Continuous (fun t => atPhase g (span*t+θ)) :=
    (at_c _).comp ((continuous_const.mul continuous_id').add continuous_const)
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t _ => k t) ((continuous_const.mul l).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,mul_one,add_comm span θ,h,mul_zero,
    zero_add,sub_self] at b
  exact (mul_eq_zero.mp b).resolve_left (mul_ne_zero (by positivity) span_pos.ne')

theorem half_constant {f g : Wave} {θ a : ℝ} (d : Diff f (g-a • (1:Wave)))
    (h : atPhase f (θ+span)=atPhase f θ) : halfMean θ g=a := by
  have k : halfMean θ 1=1 := by
    change (∫ _ in (0:ℝ)..1, (1:ℝ))=1
    simp
  simpa only [map_sub,map_smul,k,smul_eq_mul,mul_one,sub_eq_zero] using half_diff d h
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.half_constant
