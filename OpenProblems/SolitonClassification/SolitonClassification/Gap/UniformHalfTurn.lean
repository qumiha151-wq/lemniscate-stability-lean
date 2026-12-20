import SolitonClassification.Gap.AngleGapLaw

/-! # Uniform two-sided asymptotic bounds and strict overshoot of the closest half turn -/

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

theorem uniform_angle_law (C : ℝ) {δ : ℝ} (e : 0<δ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : ℝ, 0<K ∧ ∀ (p : Circuit) (l : ℝ), p.SupportLap l →
      |Physical.turn p l|≤C → p.minimumStress<η → K<p.H^2*p.minimumStress^3 →
      0<(index (Physical.turn p l):ℝ)*Physical.turn p l ∧ |relativeMiss p l-coefficient|<δ := by
  by_contra h
  push Not at h
  choose p l j b v w f using fun n : ℕ =>
    h (1/((n:ℝ)+1)) (by positivity) ((n:ℝ)+1) (by positivity)
  have a := product_sequence (p := p) v w
  have u := a.angle_law j ⟨C,b⟩
  obtain ⟨n,i,k⟩ := (u.1.and (Metric.tendsto_nhds.mp u.2 δ e)).exists
  rw [Real.dist_eq] at k
  exact (not_lt.mpr (f n i)) k

theorem strict_overshoot (C : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : ℝ, 0<K ∧ ∀ (p : Circuit) (l : ℝ), p.SupportLap l →
      |Physical.turn p l|≤C → p.minimumStress<η → K<p.H^2*p.minimumStress^3 →
      0< |(index (Physical.turn p l):ℝ)*π| ∧
        |(index (Physical.turn p l):ℝ)*π|< |Physical.turn p l| := by
  obtain ⟨η,i,K,r,h⟩ := uniform_angle_law C coefficient_pos
  refine ⟨η,i,K,r,fun p l j c v w => ?_⟩
  obtain ⟨u,t⟩ := h p l j c v w
  have a : 0<relativeMiss p l := by linarith only [(abs_lt.mp t).1]
  have m := Real.sqrt_pos.mp (product_pos (r.trans w))
  have f : 0<relativeScale p := div_pos (sq_pos_of_pos (inv_pos.mpr p.Hp)) (sq_pos_of_pos m)
  rw [relativeMiss,lt_div_iff₀ f,zero_mul] at a
  have b := sub_pos.mp a
  have q := (abs_of_pos (zero_lt_one.trans b))
  rw [←q,abs_div] at b
  have g := abs_pos.mpr (mul_ne_zero (left_ne_zero_of_mul u.ne') pi_pos.ne')
  exact ⟨g,(one_lt_div g).mp b⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.uniform_angle_law
#print axioms ClosedSimilarity.Limits.Selected.Gap.strict_overshoot
