import SolitonClassification.Gap.NoHalfReturn

/-! # Stress gap at every bounded integer multiple of a half turn, for all stress levels -/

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

open Exponential

theorem stress_gap (C : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : ℝ, 0<K ∧ ∀ (p : Circuit) (l : ℝ), p.SupportLap l →
      |Physical.turn p l|≤C → (∃ m : ℤ, Physical.turn p l=m*π) →
      η≤p.minimumStress ∨ p.H^2*p.minimumStress^3≤K := by
  by_contra! h
  choose p l j b e v w using fun n : ℕ =>
    h (1/((n:ℝ)+1)) (by positivity) ((n:ℝ)+1) (by positivity)
  have a := product_sequence (p := p) v w
  obtain ⟨n,t⟩ := (a.no_return j ⟨C,b⟩).exists
  exact t (e n)

theorem stress_gap_eventual {p : ℕ → Circuit} {l : ℕ → ℝ}
    (j : ∀ n, (p n).SupportLap (l n))
    (c : ∃ C, ∀ n, |Physical.turn (p n) (l n)|≤C)
    (q : ∀ n, ∃ m : ℤ, Physical.turn (p n) (l n)=m*π)
    (v : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 0)) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n in atTop, ((p n).H*(p n).minimumStress)^3≤K*(p n).H := by
  obtain ⟨C,b⟩ := c
  obtain ⟨η,i,K,h,w⟩ := stress_gap C
  refine ⟨K,h,?_⟩
  filter_upwards [v.eventually_lt_const i] with n k
  have a := (w _ _ (j n) (b n) (q n)).resolve_left k.not_ge
  linarith only [mul_le_mul_of_nonneg_right a (p n).Hp.le]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.stress_gap
#print axioms ClosedSimilarity.Limits.Selected.Gap.stress_gap_eventual
