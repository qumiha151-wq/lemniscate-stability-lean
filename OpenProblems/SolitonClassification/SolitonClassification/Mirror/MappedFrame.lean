import SolitonClassification.Mirror.ImageLift

/-! # The tangent and support coordinates in a lifted plane similarity -/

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

open ShapeMoments.Shooting

theorem position_deriv (p : Profile) (x : ℝ) : HasDerivAt p.X (p.T x) x :=
  p.c.lowBendingCurve.curve_deriv _

variable {p q : Profile} {j : Bool} {s r : ℝ} {z b : ℂ}

theorem lifted_tangent (e : q.X=(sim j z b ∘ p.X) ∘ label s r) (t : ℝ) :
    q.T t=(r:ℂ)*z*mirror j (p.T (s+r*t)) := by
  have d := position_deriv q t
  rw [e] at d
  have v : HasDerivAt (sim j z b ∘ p.X) (z*mirror j (p.T (s+r*t))) (label s r t) := by
    cases j
    · exact ((position_deriv p _).const_mul z).add_const b
    exact ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _
      (position_deriv p _)).const_mul z).add_const b
  rw [d.unique (v.scomp t (label_rate s r t)),Complex.real_smul,mul_assoc]

def projection (p : Profile) (t : ℝ) :=
  (p.c.tangentSupport t:ℂ)+(p.c.normalSupport t:ℂ)*Complex.I

theorem lifted_projection (h : Change p q (sense j) s r) (t : ℝ) :
    (r:ℂ)*projection q t=mirror j (projection p (s+r*t)) := by
  rw [projection,mul_add,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,
    (h.frame t).1,(h.frame t).2,Complex.ofReal_mul,projection]
  cases j <;> simp [mirror,sense,ShapeMoments.Shooting.sign]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.lifted_tangent
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.lifted_projection
