import SolitonClassification.Limits.PotentialRule

/-! # The two scaled coefficients generate exactly the physical perturbations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

def perturbation (p : Profile) : Forcing := (p.H⁻¹,p.H^2*(p.a-1),p.H^2*p.b)

theorem perturbation_x (t : ℝ) :
    atPhase (wr p.perturbation) ((viewArc g).θ t)=p.circuit.H^2*Physical.ex p.circuit t := by
  change atPhase _ (Exponential.Orbit.θ (p.transfer g) true t)=_
  rw [wr,at_add,at_scale,at_scale,Physical.at_u,Physical.at_velocity,Physical.ex,
    p.mark,p.param.1,p.param.2]
  simp only [perturbation];ring

theorem perturbation_y (t : ℝ) :
    atPhase (wi p.perturbation) ((viewArc g).θ t)=p.circuit.H^2*Physical.ey p.circuit t := by
  change atPhase _ (Exponential.Orbit.θ (p.transfer g) true t)=_
  rw [wi,at_add,at_scale,at_scale,Physical.at_u,Physical.at_velocity,Physical.ey,
    p.mark,p.param.1,p.param.2]
  simp only [perturbation];ring

def lapse (p : Profile) (t : ℝ) := Exponential.Orbit.speed p.circuit true t

theorem centered_d (q t : ℝ) : HasDerivAt (potential (viewArc g) q p.H)
    (Averaging.value (flux q (argumentInput (viewArc g) (p.lapse t) t p.perturbation))
      ((viewArc g).θ t)) t := by
  have i := potential_d q (Physical.follows (p.transfer g) t) p.circuit.Hp
    (k:=p.perturbation) (by rw [p.mark];rfl) (perturbation_x g t) (perturbation_y g t)
  rw [p.mark] at i
  exact i

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.perturbation_x
#print axioms ClosedSimilarity.Limits.Profile.perturbation_y
#print axioms ClosedSimilarity.Limits.Profile.centered_d
