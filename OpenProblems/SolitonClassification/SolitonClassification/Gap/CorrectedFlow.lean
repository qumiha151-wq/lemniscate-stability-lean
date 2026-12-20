import SolitonClassification.Gap.ComponentPrimitive

/-! # Exact derivatives after cancellation of the oscillatory vector field. -/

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

def xBar (p : Arc) (a b ε t : ℝ) := p.x t-ε/p.w t*alongP p a b t
def yBar (p : Arc) (a b ε t : ℝ) := p.y t-ε/p.w t*normalP p a b t
def wBar (p : Arc) (ε t : ℝ) := p.w t+ε*radialP p t
def ψBar (p : Arc) (ε t : ℝ) := p.ψ t+ε/p.w t*bearingP p t

def remX (p : Arc) (a b t : ℝ) :=
  -((p.sample W t*alongP p a b t+alongD p a b t)+p.sample fast t*
    (dx p a b t-meanX a (p.x t) (p.y t)))

def remY (p : Arc) (a b t : ℝ) :=
  -((p.sample W t*normalP p a b t+normalD p a b t)+p.sample fast t*
    (dy p a b t-meanY b (p.x t) (p.y t)))

def remW (p : Arc) (a b t : ℝ) :=
  radialD p a b t+p.sample fast t*(p.sample W t-2*p.x t/3)

def remΨ (p : Arc) (a b t : ℝ) :=
  p.sample W t*bearingP p t+bearingD p a b t+p.sample fast t*(p.sample R t-p.y t/3)

variable (p : Arc) {a b ε m t : ℝ} (h : run p a b ε m t)
include h

theorem weight_d : HasDerivAt (fun t => ε/p.w t) (m*(ε/p.w t*p.sample W t)) t := by
  have w := h.wp
  apply ((hasDerivAt_const t ε).div h.dw w.ne').congr_deriv
  field_simp
  ring

theorem xBar_d : HasDerivAt (xBar p a b ε)
    (m*(meanX a (p.x t) (p.y t)+ε/p.w t*remX p a b t)) t := by
  have w := h.wp
  have v := h.ep
  apply (h.dx.sub ((weight_d p h).mul (along_d p h))).congr_deriv
  rw [remX,Arc.phaseSpeed,dx]
  field_simp
  ring

theorem yBar_d : HasDerivAt (yBar p a b ε)
    (m*(meanY b (p.x t) (p.y t)+ε/p.w t*remY p a b t)) t := by
  have w := h.wp
  have v := h.ep
  apply (h.dy.sub ((weight_d p h).mul (normal_d p h))).congr_deriv
  rw [remY,Arc.phaseSpeed,dy]
  field_simp
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.xBar_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.yBar_d
