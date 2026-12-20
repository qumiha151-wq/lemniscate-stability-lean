import SolitonClassification.Reflection.RegularSine

/-! # Bounded phase evaluation after one power of the inverse span -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def scaled (f : Wave) : Data ℝ where
  toFun n := inverseSpan n*phaseSampler.pick n 1 f
  continuous_toFun := by
    apply continuous_index
    have e : Tendsto (fun j : ℕ => inverseSpan j) atTop (𝓝 0) :=
      (inverseSpan.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
    have u := Averaging.shifted_sample e (tendsto_const_nhds (x:=f)) phase
    simp only [inverse_top,zero_mul]
    apply u.congr'
    filter_upwards with j
    change _ = inverseSpan j*atPhase f (phase j*1)
    rw [mul_one]

def damping : Wave →L[ℝ] Data ℝ :=
  LinearMap.mkContinuous
    { toFun := scaled
      map_add' f g := by
        ext n
        simp only [scaled,ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add,mul_add]
      map_smul' c f := by
        ext n
        simp only [scaled,ContinuousMap.coe_mk,ContinuousMap.smul_apply,map_smul,smul_eq_mul,
          RingHom.id_apply]
        ring } ‖inverseSpan‖
    (fun f => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro n
      change ‖inverseSpan n*phaseSampler.pick n 1 f‖≤_
      rw [norm_mul]
      exact mul_le_mul (inverseSpan.norm_coe_le_norm n) (phaseSampler.bound _ _ _)
        (norm_nonneg _) (norm_nonneg _))

theorem damping_top (f : Wave) : damping f ⊤=0 :=
  zero_mul _
theorem damping_count (f : Wave) (j : ℕ) :
    damping f j=(span j)⁻¹*atPhase f (phase j) := by
  change (span j)⁻¹*atPhase f (phase j*1)=_
  rw [mul_one]

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.damping
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.damping_count
