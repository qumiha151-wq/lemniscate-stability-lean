import SolitonClassification.Limits.AxisDichotomy

/-! # Bounded turn or bounded length gives the same compactness statement -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

structure Returns (δ B : ℝ) (p : Profile) (u : ℝ) : Prop where
  floor : δ≤p.minimumStress
  lap : p.SupportLap u
  size : u≤B ∨ |p.totalTurn u|≤B

namespace Returns
variable {δ B : ℝ} {p : Profile} {u : ℝ}

theorem lower (a : Returns δ B p u) (t : ℝ) : δ≤p.slow.w t := by
  obtain ⟨_,_,_,k⟩ := p.least_stress
  exact a.floor.trans (k t)

theorem compact {p : ℕ → Profile} {u : ℕ → ℝ}
    (a : ∀ n, Returns δ B (p n) (u n)) (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (Y W : ℝ → ℂ) (L : ℝ), StrictMono φ ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Tendsto (u ∘ φ) atTop (𝓝 L) ∧ Ellipse Y W ∧ δ≤ratio Y^2 := by
  obtain ⟨c,R,j,r⟩ := per_turn_rate d
  apply support_subsequence d h (fun n => (a n).lower) (fun n => (a n).lap)
  refine ⟨max B (B/c),?_⟩
  filter_upwards [h.eventually (eventually_ge_atTop R)] with n w
  rcases (a n).size with s|s
  · exact le_max_of_le_left s
  apply le_max_of_le_right
  rw [le_div_iff₀ j,mul_comm]
  exact (r _ w (a n).lower _ (a n).lap).trans s

end Returns

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Returns.lower
#print axioms ClosedSimilarity.Limits.Selected.Returns.compact
