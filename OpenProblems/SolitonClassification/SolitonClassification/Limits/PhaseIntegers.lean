import SolitonClassification.Limits.ConstructClosed

/-! # Every zero of curvature is simple and is indexed by a half cycle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def index (s : ℝ) := (r.phaseAt s+crest)/(cycle/2)

theorem zero_iff (s : ℝ) : r.k s=0 ↔ M (r.phaseAt s+crest)=0 := by
  rw [k,Function.comp_apply,curvature,div_eq_zero_iff,or_iff_left (r.up _).ne',
    mul_eq_zero,or_iff_right (mul_pos (by positivity) r.pos).ne']

theorem simple (s : ℝ) (i : r.k s=0) : r.v s≠0 := by
  have h := oval (r.phaseAt s+crest)
  rw [(r.zero_iff s).mp i] at h
  have j : V (r.phaseAt s+crest)≠0 := by intro e;rw [e] at h;norm_num at h
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ r.pos.ne') j) (pow_ne_zero _ (r.up _).ne')

theorem index_zeros {Z : Set ℝ} (i : crossings r.k ⊆ Z) (j : Z ⊆ {x|r.k x=0}) (s : ℝ) :
    s∈Z ↔ ∃ n : ℤ, r.index s=n := by
  have e : s∈Z ↔ r.k s=0 :=
    ⟨fun h => j h,fun h => i (simple_crossing (r.k_d _) h (r.simple _ h))⟩
  simp only [e,r.zero_iff,M_zero_iff,index,div_eq_iff (div_pos cycle_pos two_pos).ne']

theorem index_drift (s : ℝ) (n : ℕ) :
    r.index (s+n*r.length)=r.index s+((2*n:ℕ):ℝ) := by
  rw [index,index,repeat_angle r.phase_step n]
  push_cast
  have := cycle_pos
  field_simp
  ring

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.simple
#print axioms ClosedSimilarity.Limits.Branch.ArcData.index_zeros
#print axioms ClosedSimilarity.Limits.Branch.ArcData.index_drift
