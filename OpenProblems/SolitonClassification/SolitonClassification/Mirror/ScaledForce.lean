import SolitonClassification.Mirror.ForceCompanion

/-! # The curvature rate, its derivative and its cubic force under a change of label -/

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

namespace Change
open ShapeMoments.Shooting
variable {p q : Profile} {δ s r : ℝ} (h : Change p q δ s r)
include h

theorem slope (t : ℝ) : q.c.v t=r^2*δ*p.c.v (s+r*t) := by
  have e := q.c.dk t
  rw [funext h.law] at e
  have k := e.unique ((((p.c.dk _).comp t (label_rate s r t)).const_mul δ).const_mul r)
  rw [k,label];ring

theorem acceleration (t : ℝ) : q.c.w t=r^3*δ*p.c.w (s+r*t) := by
  have e := q.c.dv t
  rw [funext h.slope] at e
  have k := e.unique (((p.c.dv _).comp t (label_rate s r t)).const_mul (r^2*δ))
  rw [k,label];ring

theorem force (t : ℝ) : q.c.force t=r^3*δ*p.c.force (s+r*t) := by
  rw [ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.force,h.law,h.acceleration]
  linear_combination r^3*δ*p.c.k (s+r*t)^3/2*h.sign.sq

theorem differentiated (t : ℝ) :
    q.c.k t*companion q t-q.b=r^4*δ*(p.c.k (s+r*t)*companion p (s+r*t)-p.b) := by
  have e := load_d q t
  rw [funext h.force] at e
  have k := e.unique (((load_d p _).comp t (label_rate s r t)).const_mul (r^3*δ))
  rw [k,label];ring

end Change

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.force
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.differentiated
