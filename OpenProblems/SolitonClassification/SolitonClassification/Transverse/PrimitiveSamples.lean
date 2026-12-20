import SolitonClassification.Transverse.BasicSamples

/-! # Bounds for the two vector primitives and their residuals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Sample
open Bounded

theorem spin : Bounded (fun x => x.p.axisRate x.t) := by
  simp only [Trip.axisRate]
  exact (fixed 2).mul (((force.mul (fixed Complex.I)).mul tangent).sub
    (axis.mul (v.mul force)))

theorem osc : Bounded (fun x => x.p.tangentPrim x.t) :=
  oval.sub ((fixed Complex.I).mul m)

theorem drift : Bounded (fun x => x.p.tangentDrift x.t) :=
  (m.sq.sub (fixed _)).sub ((fixed Complex.I).mul v)

theorem path : Bounded (fun x => x.p.pathPrim x.t) :=
  ((fixed 2).mul axis).mul osc

theorem tailY : Bounded (fun x => x.p.pathRest x.t) :=
  (fixed 2).mul ((spin.mul osc).sub (((axis.mul drift).mul m).mul force))

theorem load : Bounded (fun x => x.p.loadPair x.t) :=
  force.sub ((fixed (2*Complex.I)).mul along)

theorem pair : Bounded (fun x => x.p.forcePrim x.t) :=
  (((m.mul axis).mul load).div 3)

theorem tailW : Bounded (fun x => x.p.forceRest x.t) := by
  simp only [Trip.forceRest]
  exact ((((m.mul spin).mul load).sub ((((v.mul m).mul force).mul axis).mul load)).sub
    ((((fixed (2*Complex.I)).mul scale_sq).mul m).mul axis)).div 3

end Sample

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Sample.tailY
#print axioms ClosedSimilarity.Limits.Ray.Sample.tailW
