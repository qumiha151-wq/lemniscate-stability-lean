import SolitonClassification.Limits.SupportFloor

/-! # The half-turn law at every positive-stress return outside the short family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Convergence.half_angle {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, ¬(p n).TwoRoots)
    (h : ∀ n t, 0<(p n).slow.w t) :
    ∃ k : ℕ, 1≤k ∧ Tendsto (fun n => |(p n).totalTurn (u n)|) atTop (𝓝 (k*π)) := by
  obtain ⟨k,m,x⟩ := a.support_revolutions e l b j
  obtain ⟨σ,i,g⟩ := a.support_heading e l b h
  have t := g.abs
  rw [x,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k*π),
    show |σ|=1 by rcases i with rfl|rfl <;> simp,one_mul] at t
  exact ⟨k,m,t⟩

theorem half_turn_law {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → ¬p.TwoRoots →
      ∀ u, p.SupportLap u → (u≤B ∨ |p.totalTurn u|≤B) →
        ∃ k : ℕ, 1≤k ∧ |(|p.totalTurn u|)-k*π|<ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  have v (n : ℕ) (t : ℝ) : δ≤(p n).slow.w t := by
    obtain ⟨_,_,_,g⟩ := (p n).least_stress
    exact (f n).1.trans (g t)
  choose u k m b using fun n => (f n).2.2
  obtain ⟨c,R,j,r⟩ := per_turn_rate d
  have t : ∀ᶠ n in atTop, u n≤max B (B/c) := by
    filter_upwards [h.eventually (eventually_ge_atTop R)] with n w
    rcases m n with s|s
    · exact le_max_of_le_left s
    apply le_max_of_le_right
    rw [le_div_iff₀ j,mul_comm]
    exact (r _ w (v n) _ (k n)).trans s
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := support_subsequence d h v k ⟨_,t⟩
  obtain ⟨q,o,l'⟩ := a.half_angle e l (fun n => k _) (fun n => (f (φ n)).2.1)
    (fun n x => d.trans_le (v _ _))
  obtain ⟨n,z⟩ := (difference_small i l' tendsto_const_nhds).exists
  exact (b (φ n) q o).not_gt z

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.half_turn_law
