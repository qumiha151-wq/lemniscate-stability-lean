import SolitonClassification.Transverse.CommonImpact

/-! # Unconditional nonzero transverse limits on every diameter sequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open FrozenStress

def incomingConstant := Germ.canonical.exists.choose
theorem incoming_bound : incomingConstant ≤ -1/100 :=
  Germ.canonical.exists.choose_spec.1

theorem incoming_limit {z : Orbit} (d : Incoming z) :
    Tendsto z.rawI atTop (𝓝 incomingConstant) :=
  Germ.canonical.exists.choose_spec.2 z d

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem terminal_offset :
    Tendsto (fun n => (f.p n).offset) atTop (𝓝 (incomingConstant/√2)) := by
  obtain ⟨a,d,_⟩ := f.tip_exists
  have g := f.tip_converges d
  exact f.matching_limit g (incoming_limit (f.launches g).incoming)

theorem whole_profile :
    TendstoUniformlyOn (fun n => (f.p n).outgoing) (fun _ => 0) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n t => (f.p n).height (t*(f.p n).t))
      (shape (incomingConstant/√2)) atTop (Icc 0 1) :=
  ⟨f.outward_profile f.terminal_offset,f.inward_profile f.terminal_offset⟩

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.whole_profile
