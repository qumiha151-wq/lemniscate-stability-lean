import SolitonClassification.Gap.StressGap

/-! # The two-thirds exponent in the original stress normalization -/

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

theorem stress_threshold (C : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : ℝ, 0<K ∧ ∀ (p : Circuit) (l : ℝ), p.SupportLap l →
      |Physical.turn p l|≤C → (∃ m : ℤ, Physical.turn p l=m*π) →
      η≤p.minimumStress ∨ p.minimumStress≤K*(p.H⁻¹)^((2:ℝ)/3) := by
  obtain ⟨η,i,R,v,b⟩ := stress_gap C
  refine ⟨η,i,R^(1/(3:ℝ)),Real.rpow_pos_of_pos v _,fun p l j c e => ?_⟩
  rcases b p l j c e with a|a
  · exact Or.inl a
  right
  have f := p.Hp
  have q : 0<p.H⁻¹ := by positivity
  apply (pow_le_pow_iff_left₀ (floor_range p).1 (by positivity) (by decide : 3≠0)).mp
  rw [mul_pow,←Real.rpow_mul_natCast v.le,←Real.rpow_mul_natCast q.le,
    show (1/(3:ℝ))*↑(3:ℕ)=1 by norm_num,Real.rpow_one,
    show (2/(3:ℝ))*↑(3:ℕ)=↑(2:ℕ) by norm_num,Real.rpow_natCast,inv_pow,←div_eq_mul_inv,
    le_div_iff₀ (sq_pos_of_pos f),mul_comm]
  exact a

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.stress_threshold
