import SolitonClassification.Limits.MeasuredEllipse

/-! # An elliptic law uniform in the observed turning and minimum stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Convergence.elliptic_match {p : ℕ → Profile} {Y W : ℝ → ℂ} {L : ℝ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) (e : Ellipse Y W)
    {ε : ℝ} (i : 0<ε) :
    ∀ᶠ n in atTop, (p n).Matches ε := by
  obtain ⟨q,m,h,b⟩ := a.ellipse_counts (norm_pos_iff.mp e.1) l
  have c : Tendsto (fun n => (p n).laps) atTop (𝓝 (q:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [a.circuits l e m] with n j
    rw [Profile.laps,j,mul_div_cancel_right₀ _ (by positivity : 2*π≠0)]
  have u := a.minimum_limit e l
  have v : Tendsto (fun n => (p n).observedRatio) atTop (𝓝 (ratio Y)) := by
    simpa only [Profile.observedRatio,Real.sqrt_sq e.ratio_bounds.1.le] using u.sqrt
  have w := moment_continuity v (fun n => (p n).observed_range)
  have k : Tendsto (fun n => (p n).expectedLength) atTop (𝓝 L) := by
    rw [m.length]
    exact (c.div_const omega0).mul (w 1)
  have g : Tendsto (fun n => (p n).expectedCount) atTop (𝓝 (2*q*(1+ratio Y^2)*kappaStar)) :=
    ((c.const_mul 2).mul (u.const_add 1)).mul_const kappaStar
  filter_upwards [difference_small i l k,
    difference_small i b (((c.div_const omega0).mul (w 3)).const_mul γ),
    difference_small i h.changes g,difference_small i h.zeros g,
    difference_small i h.absolute (g.const_mul π)] with n a₁ a₂ a₃ a₄ a₅
  exact ⟨a₁,a₂,a₃,a₄,a₅⟩

/-- Uniform absolute errors for the normalized length, energy, both counts,
and absolute turning. Neither the limiting ellipse nor its existence as
an actual solution family needs to be specified. -/
theorem measured_turn_law {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → |p.rotation|≤B → p.Matches ε := by
  apply by_large_sequence
  intro p h b
  push Not at b
  have v (n : ℕ) (t : ℝ) : δ≤(p n).slow.w t := by
    obtain ⟨_,_,_,g⟩ := (p n).least_stress
    exact (b n).1.trans (g t)
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := turn_subsequence d h v (fun n => (b n).2.1)
  obtain ⟨n,z⟩ := (a.elliptic_match l e i).exists
  exact (b (φ n)).2.2 z

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.measured_turn_law
