import SolitonClassification.Mirror.TwoMarkedShapes

/-! # Two scalar force components recover the similarity generator -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def companion (p : Profile) (s : ℝ) :=
  p.a*p.c.tangentSupport s-p.b*p.c.normalSupport s

variable (p : Profile)

theorem load_eq (s : ℝ) :
    p.c.force s= -p.a*p.c.normalSupport s-p.b*p.c.tangentSupport s := by
  rw [←p.c.positionForce_eq,p.law]

theorem load_d (s : ℝ) :
    HasDerivAt p.c.force (p.c.k s*companion p s-p.b) s := by
  rw [show p.c.force=(fun t => -p.a*p.c.normalSupport t-p.b*p.c.tangentSupport t)
    from funext (load_eq p)]
  apply (((p.c.normalSupport_hasDerivAt s).const_mul (-p.a)).sub
    ((p.c.tangentSupport_hasDerivAt s).const_mul p.b)).congr_deriv
  rw [companion];ring

theorem companion_d (s : ℝ) :
    HasDerivAt (companion p) (p.a-p.c.k s*p.c.force s) s := by
  apply (((p.c.tangentSupport_hasDerivAt s).const_mul p.a).sub
    ((p.c.normalSupport_hasDerivAt s).const_mul p.b)).congr_deriv
  rw [load_eq];ring

structure Change (p q : Profile) (δ s r : ℝ) : Prop where
  sign : Sign δ
  rate : r≠0
  law : ∀ t, q.c.k t=r*(δ*p.c.k (s+r*t))

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.load_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.companion_d
