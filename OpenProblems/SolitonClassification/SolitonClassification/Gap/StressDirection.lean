import SolitonClassification.Gap.CorrectedFlow

/-! # Corrected stress amplitude and angle along the physical orbit. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

variable (p : Arc) {a b ε m t : ℝ} (h : run p a b ε m t)
include h

theorem wBar_d : HasDerivAt (wBar p ε)
    (m*(-p.w t*(2*p.x t/3)+ε*remW p a b t)) t := by
  have v := h.ep
  apply (h.dw.add ((radial_d p h).const_mul ε)).congr_deriv
  rw [remW,Arc.phaseSpeed]
  field_simp
  ring

theorem ψBar_d : HasDerivAt (ψBar p ε)
    (m*(-p.y t/3+ε/p.w t*remΨ p a b t)) t := by
  have w := h.wp
  have v := h.ep
  apply (h.dψ.add ((weight_d p h).mul (bearing_d p h))).congr_deriv
  rw [remΨ,Arc.phaseSpeed,show p.sample B₂ t= -2*p.sample R t from rfl]
  field_simp
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.wBar_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.ψBar_d
