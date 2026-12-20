import SolitonClassification.Limits.RealEndpoint

/-! # Slow paths with arbitrary clock and two transverse forcing errors -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

/-- θ is the oscillator phase divided by √2. ψ is the stress heading. -/
structure Arc where
  x : ℝ → ℝ
  y : ℝ → ℝ
  w : ℝ → ℝ
  θ : ℝ → ℝ
  ψ : ℝ → ℝ

namespace Arc
variable (p : Arc)

def sample (q : ℝ → ℝ → Wave) (t : ℝ) := atPhase (q (p.x t) (p.y t)) (p.θ t)
def argument (ε t : ℝ) := corrected ε (p.x t) (p.y t) (p.w t) (p.θ t) (p.ψ t)
def partRe (ε t : ℝ) := coreRe ε (p.x t) (p.y t) (p.w t) (p.θ t)
def partIm (ε t : ℝ) := coreIm ε (p.x t) (p.y t) (p.w t) (p.θ t)

def phaseSpeed (ε t : ℝ) := p.w t/ε+p.sample fast t

structure Follows (ε t m a b : ℝ) : Prop where
  wp : 0<p.w t
  ep : 0<ε
  dx : HasDerivAt p.x (m*(p.sample X₁ t+a)) t
  dy : HasDerivAt p.y (m*(p.sample X₂ t+b)) t
  dw : HasDerivAt p.w (m*(-p.w t*p.sample W t)) t
  dθ : HasDerivAt p.θ (m*p.phaseSpeed ε t/√2) t
  dψ : HasDerivAt p.ψ (m*(p.sample B₂ t/2)) t

theorem from_phase {ε t m a b : ℝ} (s : p.Follows ε t m a b) {f g : Wave}
    (i : Diff f g) :
    HasDerivAt (fun x => atPhase f (p.θ x))
      (m*p.phaseSpeed ε t*atPhase g (p.θ t)) t := by
  apply ((i _).comp t s.dθ).congr_deriv
  field_simp

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.from_phase
