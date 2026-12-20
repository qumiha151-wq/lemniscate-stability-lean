import SolitonClassification.Limits.CompactSupports

/-! # Uniform two-point localization of the minimum stress of actual immersed curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def HalfReturn (p : Profile) (u : ℝ) := ∃ j : ℤ, p.totalTurn u=j*π

theorem alternatives {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ∀ u, Returns δ B p u → HalfReturn p u →
      |p.minimumStress-1|<ε ∨ |p.minimumStress-target^2|<ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose u m r b using f
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := Returns.compact m d h
  have k (n : ℕ) := (m (φ n)).lap
  have v := a.minimum_support_limit e l k
  rcases a.drift_selection e d (fun n => (m _).floor) l k (fun n => r _) with j|j
  · rw [j,one_pow] at v
    obtain ⟨n,z⟩ := (difference_small i v tendsto_const_nhds).exists
    exact (b (φ n)).1.not_gt z
  rw [j] at v
  obtain ⟨n,z⟩ := (difference_small i v tendsto_const_nhds).exists
  exact (b (φ n)).2.not_gt z

theorem away_from_circle {δ η ε : ℝ} (d : 0<δ) (c : 0<η) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ∀ u, Returns δ B p u → HalfReturn p u →
      p.minimumStress≤1-η → |p.minimumStress-target^2|<ε := by
  obtain ⟨R,h⟩ := alternatives d (lt_min c i) B
  refine ⟨R,fun p r u m j k => ?_⟩
  rcases h p r u m j with v|v
  · linarith only [k,(abs_lt.mp (v.trans_le (min_le_left ..))).1]
  exact v.trans_le (min_le_right ..)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.alternatives
#print axioms ClosedSimilarity.Limits.Selected.away_from_circle
