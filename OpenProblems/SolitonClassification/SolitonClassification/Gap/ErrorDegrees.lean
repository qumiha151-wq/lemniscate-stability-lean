import SolitonClassification.Gap.PrimitiveSizes

/-! # The horizontal errors are cubic and the stress and angular errors quadratic. -/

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

theorem mx : Size 2 (fun s t => meanX s.p.a (s.A.x t) (s.A.y t)) :=
  ((a.mul (const γ)).raise (by decide : 0≤2)).add ((x.sq.sub y.sq).div 3)

theorem my : Size 2 (fun s t => meanY s.p.b (s.A.x t) (s.A.y t)) :=
  ((b.mul (const γ)).raise (by decide : 0≤2)).add (((x.scale 2).mul y).div 3)

theorem ex : Size 3 (fun s => remX s.A s.p.a s.p.b) :=
  (((radial.mul px).add dex).add (pulse.mul (along.sub mx))).neg

theorem ey : Size 3 (fun s => remY s.A s.p.a s.p.b) :=
  (((radial.mul py).add dey).add (pulse.mul (normal.sub my))).neg

theorem ew : Size 2 (fun s => remW s.A s.p.a s.p.b) :=
  dr.add (pulse.mul (radial.sub ((x.scale 2).div 3)))

theorem et : Size 2 (fun s => remΨ s.A s.p.a s.p.b) :=
  ((radial.mul pt).add dt).add (pulse.mul (bearing.sub (y.div 3)))

end Size

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.ex
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.ey
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.ew
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.et
