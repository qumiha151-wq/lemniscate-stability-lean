import SolitonClassification.Ray.SharpInflections

/-! # Pure support trajectories under a signed affine change of arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure RateChange (x y : Shot) (r s ε : ℝ) : Prop where
  signed : ε^2=1
  nonzero : r ≠ 0
  shape : ∀ t, y.k t = r*(ε*x.k (s+r*t))

namespace RateChange

variable {x y : Shot} {r s ε : ℝ} (h : RateChange x y r s ε)
include h

theorem velocity (t : ℝ) : y.v t = r^2*ε*x.v (s+r*t) := by
  have d := y.dk t
  rw [funext h.shape] at d
  have u : HasDerivAt (fun t => s+r*t) r t := by simpa using
    (((hasDerivAt_id' t).const_mul r).const_add s)
  exact (d.unique ((((x.dk _).comp t u).const_mul ε).const_mul r)).trans (by ring)

theorem force (t : ℝ) : y.F t = r^3*ε*x.F (s+r*t) := by
  have d := y.dv t
  rw [funext h.velocity] at d
  have u : HasDerivAt (fun t => s+r*t) r t := by simpa using
    (((hasDerivAt_id' t).const_mul r).const_add s)
  have a := d.unique (((x.dv _).comp t u).const_mul (r^2*ε))
  rw [h.shape,mul_pow,mul_pow,show ε^3=ε by rw [pow_succ,h.signed,one_mul]] at a
  linarith only [a]

theorem support {t : ℝ} (v : y.k t ≠ 0) : y.G t = r^3*x.G (s+r*t) := by
  have d := y.dF t
  rw [funext h.force] at d
  have u : HasDerivAt (fun t => s+r*t) r t := by simpa using
    (((hasDerivAt_id' t).const_mul r).const_add s)
  apply mul_left_cancel₀ v
  rw [d.unique (((x.dF _).comp t u).const_mul (r^3*ε)),h.shape]
  ring

end RateChange

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.RateChange.support
