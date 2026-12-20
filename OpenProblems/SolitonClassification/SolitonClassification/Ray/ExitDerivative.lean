import SolitonClassification.Ray.RadialStrip

/-! # The directional derivative at either stopping face is strictly outward -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem out (hit : |(x.jet R).u| = 2*q) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (x.jet t).u ^ 2) d R := by
  have i := right_mem_Icc.mpr h.order
  have p : 0 < R := by linarith [h.start,h.order]
  have v : (x.jet R).A = 4*q^2 := by
    unfold Jet.A
    rw [← sq_abs,hit]
    ring
  have n := h.positive
  have a := (h.region i).outward (by rw [v]; positivity)
    (by linarith only [v,h.bound i,sq_nonneg q])
  exact ⟨_,mul_pos (by unfold rate; positivity) a,(x.motion p).dA⟩

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.out
