import SolitonClassification.Limits.EulerTransport

/-! # A bounded periodic primitive for every centered continuous coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

def variation (f : Wave) := f-avg f • (1:Wave)

theorem variation_d (f : Wave) (t : ℝ) :
    HasDerivAt (atPhase (invert f)) (atPhase (variation f) t) t := by
  rw [invert_at]
  simpa only [variation,atPhase,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,mul_one] using centered_d f t

theorem variation_le (f : Wave) : ‖variation f‖ ≤ 2*‖f‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl (avg_bound f)

def inverseCost : ℝ := 2*cycle+2

theorem inverseCost_pos : 0 < inverseCost := by unfold inverseCost;have := cycle_pos;positivity

theorem variation_bound (f : Wave) :
    ‖invert f‖ + ‖variation f‖ ≤ inverseCost*‖f‖ := by
  rw [inverseCost,add_mul]
  exact add_le_add (prim_bound f) (variation_le f)

theorem unit_bound {d : Frame} {i j k n N : ℕ} {P : Frame.Parts} {T : Reading} {D : ℝ}
    (h : d.Controlled P) (p : 0≤D) (m : d.Dom T (N+2) D)
    (a : i≤1) (b : i+j+k≤N) (s : N≤6*n+6) :
    |T (d.act P n i j k 1 0)| ≤ 512*(n+1:ℝ)*D := by
  simpa only [norm_one,norm_zero,add_zero,mul_one] using
    d.act_bound h p m a b s 1 0

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.variation_d
#print axioms ClosedSimilarity.Limits.Exponential.variation_bound
#print axioms ClosedSimilarity.Limits.Exponential.unit_bound
