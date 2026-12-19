import SolitonClassification.Limits.PeakFrequency

/-! # No length or multiplicity restriction in the closed-period count bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Profile.peak_bound {C : ℝ} (p : Profile) (l : 2*halfTime≤p.length)
    (a : ∀ s t, s≤t → p.ArcLaw C s t) :
    p.arcFrequency (-halfTime) halfTime ≤ p.periodInflections+
      2*(C*(1/p.H+mesh p.H*halfTime)) := by
  have h : Function.Periodic p.slow.w p.length := p.stress_closed.comp norm
  have b := p.pair_bound l (a _ _ p.length_pos.le).crossing_count.1
  have i := (abs_le.mp (a 0 halfTime half_pos.le).crossing_count.2).1
  have j := (abs_le.mp (a (-halfTime+p.length) p.length
    (by linarith [half_pos])).crossing_count.2).1
  rw [←p.second_half _ h]
  unfold periodInflections inflections normalizedCount at *
  linarith

theorem lower_inflections {b : ℝ} (hb : b<kappaStar) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → b<p.periodInflections := by
  obtain ⟨C,_,a⟩ := arc_estimates
  obtain ⟨R,r⟩ := lower_length (show 2*halfTime<minLength by unfold minLength;linarith [D_pos])
  apply by_large_sequence
  intro p h k
  obtain ⟨φ,i,Y,W,g⟩ := Profile.compact h
  have m := g.vanish_error (tendsto_const_nhds (x:=(0:ℝ)))
    (tendsto_const_nhds (x:=halfTime)) C (by decide : (1:ℕ)≠0)
  have d := (m.const_mul 2).const_add b
  simp only [pow_one,sub_zero,mul_zero,add_zero] at d
  have e : frequency W (-halfTime) halfTime≤b := by
    apply le_of_tendsto_of_tendsto (g.frequency_limit tendsto_const_nhds tendsto_const_nhds) d
    filter_upwards [g.high.eventually (eventually_ge_atTop R),
      g.high.eventually (eventually_ge_atTop 1)] with n l t
    exact ((p (φ n)).peak_bound (r _ l).le (a _ t)).trans
      (add_le_add_left (le_of_not_gt (k (φ n))) _)
  exact hb.not_ge ((Profile.trace g).peak_frequency.trans e)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.lower_inflections
