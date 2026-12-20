import SolitonClassification.Limits.FreeScalePitch

/-! # The geometric formulation permits an arbitrary constant translational velocity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius

theorem geometric_exponential {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ (y : ClosedUnitFrenetCurve) (a b u v : ℝ),
      (∀ s, y.positionForce s= -a*y.normalSupport s-b*y.tangentSupport s+
        u*y.ty s-v*y.tx s) →
      (¬∃ k, ∀ t, y.k t=k) →
      ∀ o : ℝ, (∀ t, stress y t≤stress y o) → (∀ t, δ*stress y o≤stress y t) →
      0<a ∧ |b/a| ≤ C*Real.exp (-c*(stress y o/√a)) := by
  obtain ⟨c,C,i,j,h⟩ := invariant_exponential d
  refine ⟨c,C,i,j,fun y a b u v l n o m s => ?_⟩
  obtain ⟨z,r⟩ := y.exists_centered_profile_with_curvature a b u v l
  have t : z.v=y.v := by
    funext x
    have f := z.dk x
    rw [r] at f
    exact f.unique (y.dk x)
  have k : magnitude z=stress y := by
    funext x;rw [magnitude,stress,r,t]
  have w := h z y.period_pos (by rw [r];exact n) o
  rw [k] at w
  exact w m s

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.geometric_exponential
