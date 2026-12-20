import SolitonClassification.Cycles.MotionPulse

/-! # The difference of two scaled half-step endpoints at a common input -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def direction (P E : Type) [NormedAddCommGroup P] [NormedAddCommGroup E] :
    Start (ℝ × P) E := ((1,1,0),0)

def response (H : Start (ℝ × P) E → E) (a : P) (z : E) :=
  fderiv ℝ H ((0,0,a),z) (direction P E)

theorem response_limit {H : Start (ℝ × P) E → E} {a : P} {z : E}
    {p : ℕ → P} {c : ℕ → ℝ} {x : ℕ → E}
    (s : ContDiffAt ℝ ∞ H ((0,0,a),z)) (l : Tendsto c atTop atTop)
    (m : Tendsto p atTop (𝓝 a)) (b : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => c n • (H (((c n)⁻¹,(c n)⁻¹,p n),x n)-H ((0,0,p n),x n)))
      atTop (𝓝 (response H a z)) := by
  have u := l.inv_tendsto_atTop
  apply secant (s.hasStrictFDerivAt (by simp))
    ((u.prodMk_nhds (u.prodMk_nhds m)).prodMk_nhds b)
    ((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds m)).prodMk_nhds b)
  apply tendsto_const_nhds.congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with n h
  simp [direction,Prod.mk_sub_mk,Prod.smul_mk,Pi.inv_apply,h.ne']

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.response_limit
