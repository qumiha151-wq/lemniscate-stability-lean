import SolitonClassification.Limits.PeakByCounts

/-! # A physical peak law using only the full winding and sign-changing zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem winding_peak :
    ∃ R C : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H → p.TwoRoots →
      ∃ m : ℤ, m≠0 ∧ p.rotation=m*(2*π) ∧
        ∀ s, |p.H-((Ico s (s+p.c.period) ∩ crossings p.c.k).ncard:ℝ)/
          (4*kappaStar*(|(m:ℝ)|))|≤C := by
  obtain ⟨R,C,i,j⟩ := peak_from_turn
  obtain ⟨S,b⟩ := rational_converse one_pos
  refine ⟨max R S,C,i,fun p h k => ?_⟩
  obtain ⟨t,n,m,y,d,_,u,w,a,v⟩ := b p (le_of_max_le_right h) k
  obtain ⟨c,l⟩ := period_arithmetic u w d
  refine ⟨m,c,a,fun s => ?_⟩
  rw [v,←l]
  exact (j p (le_of_max_le_left h) t y).2

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.winding_peak
