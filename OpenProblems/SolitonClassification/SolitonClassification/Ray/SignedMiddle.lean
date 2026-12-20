import SolitonClassification.Ray.QuietMiddle

/-! # A uniform sign at the middle of a long shooting trajectory -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Launch

theorem middle {L a m q : ℝ} (k : Launch (L^3) a m) (scale : 10*q*L^4 ≤ 1) :
    ∃ δ H : ℝ, 0 < δ ∧ 2*L ≤ H ∧ ∀ R ≥ H, ∀ x : Shot, Near x (L^3) m →
      Strip x L R q → ∀ σ : ℝ, σ^2 = 1 → σ*x.F 0 = a/1000 → σ*x.θ ((R/2)^3) < -δ := by
  obtain ⟨δ,p,f⟩ := k.d_face
  refine ⟨δ,2*L+4/δ,p, by linarith [show 0 < 4/δ by positivity],?_⟩
  intro R hr x u h σ one e
  have l : L ≤ R/2 := by linarith [show 0 < 4/δ by positivity]
  have j : 1/δ < R/2 := by linarith [h.start,show 4/δ=4*(1/δ) by ring,show 0 < 1/δ by positivity]
  have r : 0 < R/2 := by linarith [h.start]
  obtain ⟨w,v⟩ := h.quiet scale l (by linarith)
  apply f x u σ one e _ (pow_le_pow_left₀ (by linarith [h.start]) l 3) w
  exact v.trans_lt ((div_lt_iff₀ r).mpr (by linarith only [(div_lt_iff₀ p).mp j]))

end Launch

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Launch.middle
