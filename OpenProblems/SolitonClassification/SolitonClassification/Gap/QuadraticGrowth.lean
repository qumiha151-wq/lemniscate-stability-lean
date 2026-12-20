import SolitonClassification.Gap.PitchFactors

/-! # Quadratic harmonics and the linear growth of their gradients -/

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

namespace Size

theorem quad (q : Quad) : Size 2 (fun s => s.A.sample q.val) :=
  ((((wave q.base).raise (by decide : 0≤2)).add (x.sq.mul (wave q.xx))).add
    ((x.mul y).mul (wave q.xy))).add (y.sq.mul (wave q.yy))

theorem gradX (q : Quad) : Size 1 (fun s => s.A.sample q.dx) :=
  ((x.scale 2).mul (wave q.xx)).add (y.mul (wave q.xy))

theorem gradY (q : Quad) : Size 1 (fun s => s.A.sample q.dy) :=
  (x.mul (wave q.xy)).add ((y.scale 2).mul (wave q.yy))

theorem linear (P Q : Wave) : Size 1 (fun s t => s.A.x t*read s.A P t+s.A.y t*read s.A Q t) :=
  (x.mul (wave P)).add (y.mul (wave Q))

end Size

namespace Estimate

theorem part₁ : RegularSize 1 Support.part₁ :=
  pair (lift (Size.linear A B)) (lift (Size.linear C E))

theorem part₂ : RegularSize 2 Support.part₂ :=
  pair (lift (Size.quad realSource.correction)) (lift (Size.quad imagSource.correction))

theorem decay : RegularSize 1 Support.decayRate := lift Size.radial

theorem fast : RegularSize 1 Support.fastRate := lift Size.pulse

theorem spin : RegularSize 1 Support.spinRate := (lift (Size.bearing.scale (-2))).imag

end Estimate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.part₁
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.part₂
