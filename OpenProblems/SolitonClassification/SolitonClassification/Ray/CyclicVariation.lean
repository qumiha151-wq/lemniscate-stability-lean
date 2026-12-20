import SolitonClassification.Ray.CyclicEnergy

/-! # Exact first variations of the two modes and the support error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Jet.Motion

variable {y : ℝ → Jet} {r : ℝ} (m : Motion y r)
include m

theorem du : HasDerivAt (fun t => (y t).u)
    (rate r * ((y r).u + (y r).perturb (slow r))) r := by
  convert (m.da.add m.db).add m.dc using 1 <;> try rfl
  unfold u perturb
  ring

theorem dA : HasDerivAt (fun t => (y t).A) (rate r * (y r).growth (slow r)) r := by
  convert m.du.pow 2 using 1 <;> try rfl
  simp [growth,A]
  ring

theorem dZ : HasDerivAt (fun t => (y t).Z) (rate r * (y r).decay (slow r)) r := by
  convert (((m.da.sub m.db).pow 2).add ((m.db.sub m.dc).pow 2)).add
    ((m.dc.sub m.da).pow 2) using 1 <;> try rfl
  simp [decay,Z,u]
  ring

theorem dD : HasDerivAt (fun t => (y t).d^2) (rate r * (y r).drift (slow r)) r := by
  convert m.dd.pow 2 using 1 <;> try rfl
  simp [drift]
  ring

theorem dW : HasDerivAt (fun t => (y t).W)
    (rate r*((y r).growth (slow r)+(y r).decay (slow r)+(y r).drift (slow r))) r := by
  convert (m.dA.add m.dZ).add m.dD using 1 <;> try rfl
  ring

end Jet.Motion

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.Motion.dA
#print axioms ClosedSimilarity.Limits.Ray.Jet.Motion.dZ
#print axioms ClosedSimilarity.Limits.Ray.Jet.Motion.dW
