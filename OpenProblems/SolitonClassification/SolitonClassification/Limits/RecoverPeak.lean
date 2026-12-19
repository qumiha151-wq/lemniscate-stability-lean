import SolitonClassification.Limits.UniformRates

/-! # The signed support angle recovers the peak stress up to a bounded absolute error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem invert_turn_estimate {H t C : ℝ} (i : 0<H) (c : 0<C)
    (j : 2*C/fastTurn≤H) (b : |H*(|t|)-fastTurn|≤C/H) :
    0< |t| ∧ |H-fastTurn/(|t|)|≤2*C/fastTurn := by
  have p := fastTurn_pos
  have l : C/H≤fastTurn/2 := by
    rw [div_le_iff₀ i]
    linarith [(div_le_iff₀ p).mp j]
  have d : fastTurn/2≤H*(|t|) := by linarith [(abs_le.mp b).1]
  have k := pos_of_mul_pos_right (lt_of_lt_of_le (div_pos p two_pos) d) i.le
  refine ⟨k,?_⟩
  rw [show H-fastTurn/(|t|)=(H*(|t|)-fastTurn)/(|t|) by
    rw [sub_div,mul_div_cancel_right₀ _ k.ne'],abs_div,abs_abs]
  apply (div_le_div_of_nonneg_right b k.le).trans
  rw [div_div,div_le_div_iff₀ (mul_pos i k) p]
  nlinarith [mul_le_mul_of_nonneg_left d c.le]

theorem peak_from_turn :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → ∀ t, Returns p t →
      t≠0 ∧ |p.H-fastTurn/(|t|)|≤C := by
  obtain ⟨R,C,c,j⟩ := uniform_rates
  have l := fastTurn_pos
  refine ⟨max R (2*C/fastTurn),2*C/fastTurn,by positivity,fun p h t b => ?_⟩
  obtain ⟨v,i,k,rfl⟩ := b
  have a := j _ (le_of_max_le_left h) _ ⟨i,k⟩
  obtain ⟨u,w⟩ := invert_turn_estimate p.Hp c (le_of_max_le_right h) a.turn
  exact ⟨abs_pos.mp u,w⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.peak_from_turn
