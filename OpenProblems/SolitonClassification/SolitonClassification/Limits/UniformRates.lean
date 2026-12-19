import SolitonClassification.Limits.BranchRates

/-! # One estimate for both orientations and all actual two-inflection periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem fastLength_pos : 0<fastLength := mul_pos (by positivity) cycle_pos
theorem fastTurn_pos : 0<fastTurn := mul_pos fastLength_pos omega0_pos

theorem uniform_rates :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → ∀ v, TwoLap p v → Rates p v C := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := two_signs
  obtain ⟨R,i⟩ := covers_both f g
  obtain ⟨S,C,c,j⟩ := f.quantitative
  obtain ⟨T,D,_,k⟩ := g.quantitative
  refine ⟨max R (max S T),max C D,c.trans_le (le_max_left _ _),fun p h v b => ?_⟩
  simp only [max_le_iff] at h
  rcases i _ h.1 _ b.returns with ⟨_,_,m⟩|⟨_,_,m⟩
  · exact (j _ h.2.1 m _ b).mono (le_max_left _ _)
  exact (k _ h.2.2 m _ b).mono (le_max_right _ _)

theorem rates_physical :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → ∀ v, TwoLap p v →
      |v-fastLength/p.H|≤C/p.H^2 ∧
      |(|p.totalTurn v|)-fastTurn/p.H|≤C/p.H^2 ∧
      |p.minimumStress-1|≤C/p.H := by
  obtain ⟨R,C,i,j⟩ := uniform_rates
  refine ⟨R,C,i,fun p h v b => ?_⟩
  have a := j p h v b
  have k (x y : ℝ) (e : |p.H*x-y|≤C/p.H) : |x-y/p.H|≤C/p.H^2 := by
    rw [show x-y/p.H=(p.H*x-y)/p.H by rw [sub_div,mul_div_cancel_left₀ _ p.Hp.ne'],abs_div,abs_of_pos p.Hp,
      sq,←div_div]
    exact div_le_div_of_nonneg_right e p.Hp.le
  exact ⟨k _ _ a.length,k _ _ a.turn,a.minimum⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.uniform_rates
#print axioms ClosedSimilarity.Limits.Branch.rates_physical
