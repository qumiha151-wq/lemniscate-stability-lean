import SolitonClassification.Gap.ClosedQuantization

/-! # The gap on a closed similarity curve, with no normalization or rotation restriction -/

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

open Radius

theorem closed_stress_gap (B : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ C : ℝ, 0<C ∧ ∀ (y : ClosedUnitFrenetCurve) (a b u v : ℝ),
      (∀ s, y.positionForce s= -a*y.normalSupport s-b*y.tangentSupport s+
        u*y.ty s-v*y.tx s) → (¬∃ k, ∀ t, y.k t=k) →
      |∫ x in (0:ℝ)..y.period, y.k x|≤B →
      ∀ o : ℝ, (∀ t, stress y t≤stress y o) →
        η*stress y o≤sInf (range (stress y)) ∨
        (sInf (range (stress y)))^3≤C*a*stress y o := by
  obtain ⟨η,j,C,i,h⟩ := invariant_gap B
  refine ⟨η,j,C,i,fun y a b u v l n e o m => ?_⟩
  obtain ⟨z,r⟩ := y.exists_centered_profile_with_curvature a b u v l
  have t : z.v=y.v := by
    funext x
    have f := z.dk x
    rw [r] at f
    exact f.unique (y.dk x)
  have k : magnitude z=stress y := by
    funext x;rw [magnitude,stress,r,t]
  rw [←k]
  apply h z y.period_pos (by rw [r];exact n) o (by rwa [k]) (by rwa [r])
  obtain ⟨m,w⟩ := closed_quantization y
  refine ⟨2*m,?_⟩
  rw [r,w]
  push_cast
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.closed_stress_gap
