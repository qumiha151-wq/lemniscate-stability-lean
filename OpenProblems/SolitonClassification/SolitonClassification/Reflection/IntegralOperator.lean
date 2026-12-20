import SolitonClassification.Reflection.ProductSampler

/-! # Bounded Volterra integration across all frequencies -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

def collect : Path V →ₗ[ℝ] Path E where
  toFun z := ⟨fun p => ∫ t in (0:ℝ)..(p.2:ℝ), b.scan z p.1 t,b.primitive z⟩
  map_add' f g := by
    ext p
    simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,scan,slice,map_add]
    exact intervalIntegral.integral_add ((b.scan_c f _).intervalIntegrable _ _)
      ((b.scan_c g _).intervalIntegrable _ _)
  map_smul' r f := by
    ext p
    simp only [RingHom.id_apply,ContinuousMap.coe_mk,ContinuousMap.smul_apply,scan,slice,map_smul]
    exact intervalIntegral.integral_smul _ _

theorem scan_bound (z : Path V) (n : Index) (t : ℝ) :
    ‖b.scan z n t‖≤‖z‖ :=
  (b.bound n t _).trans (z.norm_coe_le_norm _)

theorem collect_bound (z : Path V) : ‖b.collect z‖≤‖z‖ := by
  apply ((b.collect z).norm_le (norm_nonneg _)).mpr
  intro p
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=b.scan z p.1)
    (a:=(0:ℝ)) (b:=(p.2:ℝ)) (fun t _ => b.scan_bound z p.1 t)
  rw [sub_zero,abs_of_nonneg p.2.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) p.2.2.2)

def integral : Path V →L[ℝ] Path E :=
  b.collect.mkContinuous 1 (fun z => by rw [one_mul];exact b.collect_bound z)

theorem integral_eq (z : Path V) (p : Domain) :
    b.integral z p=∫ t in (0:ℝ)..(p.2:ℝ), b.scan z p.1 t := rfl

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.collect_bound
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.integral_eq
