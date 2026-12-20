import SolitonClassification.Gap.WaveSizes

/-! # Uniform sizes of the first primitives and their slow derivatives. -/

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

theorem pr : Size 1 (fun s => radialP s.A) :=
  ((x.mul (wave G)).add (y.mul (wave (U*u)))).div 3

theorem pt : Size 1 (fun s => bearingP s.A) :=
  ((x.mul (wave (U*u))).sub (y.mul (wave G))).div 3

theorem dr : Size 2 (fun s => radialD s.A s.p.a s.p.b) :=
  ((along.mul (wave G)).add (normal.mul (wave (U*u)))).div 3

theorem dt : Size 2 (fun s => bearingD s.A s.p.a s.p.b) :=
  ((along.mul (wave (U*u))).sub (normal.mul (wave G))).div 3

theorem px : Size 2 (fun s => alongP s.A s.p.a s.p.b) :=
  ((((a.mul (wave r)).add (b.mul (wave U))).raise (by decide : 0≤2)).sub
    (y.mul pt)).add ((x.div 2).mul pr)

theorem py : Size 2 (fun s => normalP s.A s.p.a s.p.b) :=
  ((((a.neg.mul (wave U)).add (b.mul (wave r))).raise (by decide : 0≤2)).add
    (x.mul pt)).add ((y.div 2).mul pr)

theorem dex : Size 3 (fun s => alongD s.A s.p.a s.p.b) :=
  ((normal.mul pt).add (y.mul dt)).neg.add
    (((along.div 2).mul pr).add ((x.div 2).mul dr))

theorem dey : Size 3 (fun s => normalD s.A s.p.a s.p.b) :=
  ((along.mul pt).add (x.mul dt)).add
    (((normal.div 2).mul pr).add ((y.div 2).mul dr))

end Size

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.px
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.dey
