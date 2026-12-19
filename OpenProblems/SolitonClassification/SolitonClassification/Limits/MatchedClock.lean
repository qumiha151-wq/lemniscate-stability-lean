import SolitonClassification.Limits.AgreementLimit

/-! # Matching the phase states fixes the crest amplitude and arclength speed -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure Fitted {p : Profile} (g : p.slow.Chart) (r : ArcData) : Prop where
  param : r.e=parameter g
  agrees : path p g=comparePath p.slow.rate (relativeScale g) r.z

namespace Fitted
variable {p : Profile} {g : p.slow.Chart} {r : ArcData} (a : Fitted g r)
include a

theorem scaled : Scaled p.slow.rate (relativeScale g) r.e r.y r.z := by
  rw [a.param]
  exact at_parameter g (a.param ▸ r.regular)

theorem amplitude : r.A=p.A*relativeScale g := by
  apply (sq_eq_sq₀ r.pos.le (mul_pos p.Ap (rel_pos g)).le).mp
  apply mul_left_cancel₀ r.ep.ne'
  rw [r.scale,mul_pow,p.A_sq]
  have d := a.scaled.link
  rw [p.rate_eq] at d
  have b := (div_eq_iff (by positivity : (√2:ℝ)≠0)).mp
    (show r.e*p.H*relativeScale g^2/√2=1 by convert d using 1;ring)
  linarith

theorem speed (x : ℝ) :
    p.slow.speed (g.time x)=relativeScale g/lapse r.z (p.slow.rate*x) := by
  rw [←speed_eq (p:=p) (g.live _),g.position,g.velocity]
  change Phased.speed (eps p.slow.rate) (M _) (V _) (path p g x)=_
  rw [a.agrees,comparePath]
  exact a.scaled.scaled_speed _

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.amplitude
#print axioms ClosedSimilarity.Limits.Branch.Fitted.speed
