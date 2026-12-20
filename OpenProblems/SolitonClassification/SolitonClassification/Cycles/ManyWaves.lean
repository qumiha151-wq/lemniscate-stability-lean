import SolitonClassification.Cycles.ScaleFit

/-! # Divergence of the stress scale at fixed cutoff when the count grows -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
theorem joint_fit {δ ε : ℝ} (d : 0<δ) (j : 0<ε) {N : ℕ} (i : 0<N) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → |p.rotation|=N*(2*π) →
      ∀ r, Selects r p → Fit r ε N p := by
  obtain ⟨R,h⟩ := high_fit d j i 1
  obtain ⟨S,k⟩ := high_fit d j i target
  refine ⟨max R S,fun p a b c r x => ?_⟩
  rcases x with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact h p (le_of_max_le_left a) b c (.inl ⟨u,rfl⟩)
  exact k p (le_of_max_le_right a) b c (.inr ⟨u,rfl⟩)

theorem many_waves {δ : ℝ} (d : 0<δ) {N : ℕ} (i : 0<N) :
    ∃ R, ∀ T : ℝ, ∀ᶠ M in atTop, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      Mirror.Counted N M p → T≤p.H := by
  obtain ⟨R,h⟩ := joint_fit d one_pos i
  let C := max 0 (max (inflectionLimit 1 N) (inflectionLimit target N))+1
  have cp : 0<C := add_pos_of_nonneg_of_pos (le_max_left _ _) one_pos
  refine ⟨R,fun T => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C*T))]
    with M u p x v w
  have y (r : ℝ) (b : Selects r p) : 2*(M:ℝ)/p.H < inflectionLimit r N+1 := by
    have j := (abs_lt.mp (h p x v w.winding r b).density).2
    rw [actual_count w] at j
    linarith only [j]
  have t : 2*(M:ℝ)/p.H<C := by
    by_cases g : p.TwoRoots
    · exact (y 1 (.inl ⟨g,rfl⟩)).trans_le
        (add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _)
    exact (y target (.inr ⟨g,rfl⟩)).trans_le
      (add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) _)
  apply le_of_mul_le_mul_left _ cp
  change C*T≤(M:ℝ) at u
  linarith only [u,(div_lt_iff₀ p.Hp).mp t,Nat.cast_nonneg (α:=ℝ) M]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.many_waves
