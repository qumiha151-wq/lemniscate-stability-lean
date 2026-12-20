import SolitonClassification.Gap.PrincipalValue

/-! # Evaluate the fourth-order flux on arbitrary observations of a support sequence -/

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

open Exponential
namespace Support
variable (s : Support)


def flux (b : Cubic) (t : ℝ) (z : ℂ) := normalizedFlux b (s.q t) (s.j t) (s.rad t) (s.rX t) (s.rY t) z
def correction (b : Cubic) (k t : ℝ) := action b k (s.aX t) (s.aY t) (s.fX t) (s.fY t)
def primitive (b : Cubic) (k t : ℝ) := potential b k (s.aX t) (s.aY t)

theorem primitive_period (b : Cubic) (k : ℝ) : Function.Periodic (s.primitive b k) s.l := by
  intro t
  rw [primitive,primitive,s.aX_period t,s.aY_period t]

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem primitive_d (b : Cubic) (k t : ℝ) :
    HasDerivAt (s.primitive b k) (((s.σ t*s.vU t:ℝ):ℂ)*s.correction b k t) t :=
  scaled_potential b k (d.aX_d t) (d.aY_d t)

end Directed

namespace Spot
variable {s : ℕ → Support} {t : ℕ → ℝ} {k : ℝ} (o : Spot s t)

theorem residual (a : Aligned s k) (b : Cubic) {z : ℕ → ℂ}
    (h : Tendsto z atTop (𝓝 o.Z)) :
    Tendsto (fun n => (s n).flux b (t n) (z n)-(s n).correction b k (t n))
      atTop (𝓝 (-defect b k)) := by
  have l (v : o.R=0) : o.Z=coord o.X o.Y^2 := by rw [Z,v,principal_zero]
  have x := o.x a.toRegime
  have y := o.y a.toRegime
  exact action_limit b a.nonzero (o.transverse a) (o.split a.toRegime) (o.balance a) l x y
    (a.dx y) (a.dy x) o.zoom o.radius (a.raw t) o.loadX o.loadY h

end Spot

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.primitive_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.residual
