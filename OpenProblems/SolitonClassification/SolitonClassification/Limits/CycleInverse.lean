import SolitonClassification.Limits.CyclePrimitive

/-! # A bounded inverse to differentiation modulo constants on the circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def primL : Wave →ₗ[ℝ] Wave where
  toFun := prim
  map_add' f g := by
    apply wave_ext
    intro x
    change atPhase (prim (f+g)) x=atPhase (prim f) x+atPhase (prim g) x
    have e : atPhase (f+g)=atPhase f+atPhase g := rfl
    simp only [prim_at,centered,cumulative,e,Pi.add_apply,map_add]
    rw [intervalIntegral.integral_add ((at_c f).intervalIntegrable _ _)
      ((at_c g).intervalIntegrable _ _)]
    ring
  map_smul' c f := by
    apply wave_ext
    intro x
    change atPhase (prim (c • f)) x=c*atPhase (prim f) x
    have e : atPhase (c • f)=c • atPhase f := rfl
    simp only [prim_at,centered,cumulative,e,Pi.smul_apply,
      intervalIntegral.integral_const_mul,map_smul,smul_eq_mul]
    ring

theorem prim_bound (f : Wave) : ‖primL f‖≤2*cycle*‖f‖ := by
  have i := cycle_pos
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  obtain ⟨x,b,rfl⟩ := representative t
  change ‖atPhase (prim f) x‖≤_
  rw [prim_at,centered]
  have j := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x)
    (fun t _ => at_bound f t)
  rw [sub_zero,abs_of_nonneg b.1] at j
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Real.norm_of_nonneg b.1]
  apply (add_le_add j (mul_le_mul_of_nonneg_left (avg_bound f) b.1)).trans
  nlinarith [mul_le_mul_of_nonneg_right b.2.le (norm_nonneg f)]

def invert := primL.mkContinuous (2*cycle) prim_bound

theorem invert_at (f : Wave) : atPhase (invert f)=centered f := prim_at f

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.prim_bound
#print axioms ClosedSimilarity.Limits.Branch.invert_at
