import SolitonClassification.Gap.QuadraticGrowth

/-! # The residual force costs exactly one power of height and one of pitch -/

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

theorem DrivenSize.change (q : Quad) :
    DrivenSize 1 (fun s t => s.A.change q (s.sourceX t) (s.sourceY t) t) :=
  (DrivenSize.sx.mul (Size.gradX q.correction)).add (DrivenSize.sy.mul (Size.gradY q.correction))

namespace Estimate

theorem first : PitchSize 0 Support.firstForce :=
  pair (DrivenSize.tilt A B) (DrivenSize.tilt C E)

theorem anti : PitchSize 0 Support.liftForce :=
  pair (DrivenSize.anti A B) (DrivenSize.anti C E)

theorem shift : PitchSize 1 Support.shiftForce :=
  pair (DrivenSize.change realSource) (DrivenSize.change imagSource)

theorem perturbation : PitchSize 1 Support.perturbation :=
  shift.sub ((anti.rev (decay.add spin)).add (first.rev fast))

end Estimate

theorem driven_remainder :
    ∃ C : ℝ, 0<C ∧ ∀ (s : Support) t, ‖s.perturbation t‖≤C* |s.p.b| *s.height t := by
  obtain ⟨C,h,b⟩ := Estimate.perturbation
  exact ⟨C,h,fun s t => by simpa only [pow_one] using b s t⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.anti
#print axioms ClosedSimilarity.Limits.Selected.Gap.driven_remainder
