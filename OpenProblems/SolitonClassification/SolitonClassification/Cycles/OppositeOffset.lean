import SolitonClassification.Cycles.ResponseDifference

/-! # A local two-launch formula for the exceptional phase separation -/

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

theorem opposite_offset {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H K : Start (ℝ × P) E → E} {a : P} {z v : E} {L : E →L[ℝ] E}
    {p : ℕ → P} {c : ℕ → ℝ} {x y : ℕ → E}
    (s : ContDiffAt ℝ ∞ H ((0,0,a),z)) (t : ContDiffAt ℝ ∞ K ((0,0,a),z))
    (e : ∀ᶠ w in 𝓝 (a,z), H ((0,0,w.1),w.2)=K ((0,0,w.1),w.2))
    (l : Tendsto c atTop atTop) (m : Tendsto p atTop (𝓝 a)) (b : Tendsto x atTop (𝓝 z))
    (r : Pulse (halfMap H p c) z c v L) (u : Pulse (halfMap K p c) z c v L)
    (d : Tendsto (fun n => c n^2 • pairDiff (x n) (y n)
        (after (halfMap K p c) (halfMap H p c) n (x n)))
      atTop (𝓝 ((1/4:ℝ) • ((L+L : E →L[ℝ] E) (v+v))))) :
    Tendsto (fun n => c n^2 • (halfMap H p c n (x n)-y n))
      atTop (𝓝 ((1/2:ℝ) • (response H a z-response K a z))) :=
  cancel_projected r u b (ContinuousLinearMap.id ℝ E) d (response_diff s t e l m b)

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.opposite_offset
