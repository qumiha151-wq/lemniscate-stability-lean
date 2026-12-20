import SolitonClassification.Gap.UniformObservation

/-! # Uniform residuals of the circle and its two angular equations -/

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

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem circle (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ t, |(s n).aX t^2+(s n).aY t^2-k*(s n).aY t| < ε := by
  apply a.uniform (P := fun s t => |s.aX t^2+s.aY t^2-k*s.aY t|<ε)
  intro u t b o
  have y := o.y b.toRegime
  have v := ((((o.x b.toRegime).pow 2).add (y.pow 2)).sub (y.const_mul k)).abs
  rw [o.circle b,sub_self,abs_zero] at v
  exact v.eventually_lt_const h

theorem uniform_dx (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ t, |(s n).fX t-driftX k ((s n).aY t)| < ε := by
  apply a.uniform (P := fun s t => |s.fX t-driftX k (s.aY t)| < ε)
  intro u t b o
  have y := o.y b.toRegime
  have v := ((b.dx y).sub (((y.const_mul 2).const_sub k).div_const 3)).abs
  change Tendsto _ _ (𝓝 |driftX k _-driftX k _|) at v
  rw [sub_self,abs_zero] at v
  exact v.eventually_lt_const h

theorem uniform_dy (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ t, |(s n).fY t-driftY ((s n).aX t)| < ε := by
  apply a.uniform (P := fun s t => |s.fY t-driftY (s.aX t)| < ε)
  intro u t b o
  have x := o.x b.toRegime
  have v := ((b.dy x).sub ((x.const_mul 2).div_const 3)).abs
  change Tendsto _ _ (𝓝 |driftY _-driftY _|) at v
  rw [sub_self,abs_zero] at v
  exact v.eventually_lt_const h

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.circle
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.uniform_dx
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.uniform_dy
