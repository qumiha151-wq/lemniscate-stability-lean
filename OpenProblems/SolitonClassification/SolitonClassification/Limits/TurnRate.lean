import SolitonClassification.Limits.ChangeOrigin
import SolitonClassification.Limits.MeanIncrement

/-! # The support rotation rate is uniformly separated from zero at positive stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

set_option maxHeartbeats 92000 in
theorem per_turn_rate {δ : ℝ} (d : 0<δ) :
    ∃ (c R : ℝ), 0<c ∧ ∀ p : Profile, R≤p.H → (∀ t, δ≤p.slow.w t) →
      ∀ u, p.SupportLap u → c*u≤|p.totalTurn u| := by
  by_contra! f
  have w (n : ℕ) := f (1/(n+1)) n (by positivity)
  choose p h m u k r using w
  have l : Tendsto (fun n => (p n).H) atTop atTop :=
    tendsto_atTop_mono h tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n => (p n).totalTurn (u n)/u n) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (k n).positive,
      div_le_iff₀ (k n).positive]
    exact (r n).le
  have j : Tendsto (fun n => spin ((p n).totalTurn (u n)/u n*probe δ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,zero_mul,spin_zero] using
      (spin_c.tendsto _).comp (v.mul_const (probe δ))
  choose x a using fun n => (p n).mean_direction (k n)
    (fun t => d.trans_le (m n t)) (probe δ)
  obtain ⟨φ,i,Y,W,g⟩ := Profile.shift_compact l x
  apply g.changed_direction d (fun n t => m (φ n) (x (φ n)+t))
    (fun n t => (p (φ n)).slow_unit (x (φ n)+t)) (j.comp i.tendsto_atTop)
  intro n
  change (p (φ n)).slow.e (x (φ n)+probe δ)=_*(p (φ n)).slow.e (x (φ n)+0)
  rw [add_zero]
  exact a (φ n)

theorem rotation_rate {δ : ℝ} (d : 0<δ) :
    ∃ (c R : ℝ), 0<c ∧ ∀ p : Profile, R≤p.H → (∀ t, δ≤p.slow.w t) →
      c*p.length≤|p.rotation| := by
  obtain ⟨c,R,i,k⟩ := per_turn_rate d
  refine ⟨c,R,i,fun p j h => ?_⟩
  have e := k _ j h _ p.lap
  rwa [Profile.totalTurn,show p.A*p.length=p.c.period from mul_div_cancel₀ _ p.Ap.ne'] at e

theorem zero_turn_low {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → p.rotation=0 → ∃ t, p.slow.w t<δ := by
  obtain ⟨c,R,i,k⟩ := rotation_rate d
  refine ⟨R,fun p j h => ?_⟩
  by_contra! u
  have e := k _ j u
  rw [h,abs_zero] at e
  exact (mul_pos i p.length_pos).not_ge e

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.per_turn_rate
#print axioms ClosedSimilarity.Limits.rotation_rate
#print axioms ClosedSimilarity.Limits.zero_turn_low
