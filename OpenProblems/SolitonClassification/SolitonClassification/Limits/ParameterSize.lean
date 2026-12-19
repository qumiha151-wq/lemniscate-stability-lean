import SolitonClassification.Limits.ReturnMultiple

/-! # The section parameter becomes uniformly small at high stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem section_identity {p : Profile} (g : p.slow.Chart) :
    parameter g*p.H*p.slow.w (g.time 0)=√2 := by
  have i := p.Hp
  have j := g.live (g.time 0)
  rw [parameter,relativeScale,Real.sq_sqrt j.le,Profile.rate_eq]
  field_simp

theorem small_parameter {ε : ℝ} (i : 0<ε) :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → ∀ g : p.slow.Chart, parameter g<ε := by
  obtain ⟨R,a⟩ := high_minimum (by norm_num : (1:ℝ)/2<1)
  refine ⟨max R (2*√2/ε),fun p h j g => ?_⟩
  obtain ⟨_,_,_,v⟩ := p.least_stress
  have w := (a _ (le_of_max_le_left h) j).trans_le (v (g.time 0))
  have b := (div_le_iff₀ i).mp (le_of_max_le_right h)
  have k := mul_lt_mul_of_pos_left w (mul_pos (par_pos g) p.Hp)
  rw [section_identity] at k
  apply lt_of_mul_lt_mul_right _ p.Hp.le
  linarith

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.small_parameter
