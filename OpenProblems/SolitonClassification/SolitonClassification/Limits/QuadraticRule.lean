import SolitonClassification.Limits.PhaseArc

/-! # Chain rule for a correction with a phase-dependent quadratic coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc) {ε t m a b : ℝ} (s : p.Follows ε t m a b)

include s

theorem quad_rule (q : Quad) (z : q.centered) :
    HasDerivAt (p.sample q.correction.val)
      (m*((p.sample X₁ t+a)*p.sample q.correction.dx t+
          (p.sample X₂ t+b)*p.sample q.correction.dy t-
          p.phaseSpeed ε t*p.sample q.val t)) t := by
  obtain ⟨i,j,k,l⟩ := z
  have h {f : Wave} (u : avg f=0) := p.from_phase s (integral_diff u).neg
  simp only [sample,Quad.val,Quad.dx,Quad.dy,Quad.correction,at_add,at_scale]
  apply ((((h i).add ((s.dx.pow 2).mul (h j))).add
    ((s.dx.mul s.dy).mul (h k))).add ((s.dy.pow 2).mul (h l))).congr_deriv
  simp only [sample,at_neg,Pi.pow_apply,Pi.mul_apply]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.quad_rule
