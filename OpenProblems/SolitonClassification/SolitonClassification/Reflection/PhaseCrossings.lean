import SolitonClassification.Reflection.TurnClosure

/-! # Simple curvature zeros with an increasing integer coordinate -/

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

namespace Journey
variable (p : Journey)

open Phased

def phaseAt (s : ℝ) := phase p.j*p.parameter s
def index (s : ℝ) := (p.phaseAt s+crest)/(cycle/2)

theorem phase_pos : 0<phase p.j := by
  have := p.count
  have := cycle_pos
  unfold phase;positivity

theorem phaseAt_c : Continuous p.phaseAt := continuous_const.mul p.parameter.continuous
theorem phaseAt_mono : StrictMono p.phaseAt :=
  fun _ _ h => mul_lt_mul_of_pos_left (p.parameter.strictMono h) p.phase_pos

theorem phaseAt_step (s : ℝ) : p.phaseAt (s+p.length)=p.phaseAt s+p.j*cycle := by
  rw [phaseAt,phaseAt,p.parameter_step,phase];ring

theorem zero_iff (s : ℝ) : p.k s=0 ↔ M (p.phaseAt s+crest)=0 := by
  rw [k,Function.comp_apply,curvature,U0,U,at_scale,at_m,mul_eq_zero,
    or_iff_right (p.amp_pos _).ne',mul_eq_zero,
    or_iff_right (show (√2:ℝ)≠0 by positivity)]
  rfl

theorem simple (s : ℝ) (i : p.k s=0) : p.v s≠0 := by
  have h := oval (p.phaseAt s+crest)
  rw [(p.zero_iff s).mp i] at h
  have b : V (p.phaseAt s+crest)≠0 := by intro e;rw [e] at h;norm_num at h
  rw [v,Function.comp_apply,slope,v0,at_v]
  exact mul_ne_zero (sq_pos_of_pos (p.amp_pos _)).ne' b

theorem index_zeros {Z : Set ℝ} (i : crossings p.k ⊆ Z) (j : Z ⊆ {x|p.k x=0}) (s : ℝ) :
    s∈Z ↔ ∃ n : ℤ, p.index s=n := by
  have e : s∈Z ↔ p.k s=0 :=
    ⟨fun h => j h,fun h => i (simple_crossing (p.k_d _) h (p.simple _ h))⟩
  simp only [e,p.zero_iff,M_zero_iff,index,div_eq_iff (div_pos cycle_pos two_pos).ne']

theorem index_drift (s : ℝ) (n : ℕ) :
    p.index (s+n*p.length)=p.index s+((2*p.j*n:ℕ):ℝ) := by
  rw [index,index,repeat_angle p.phaseAt_step n]
  push_cast
  have := cycle_pos
  field_simp
  ring

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.simple
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.index_zeros
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.index_drift
