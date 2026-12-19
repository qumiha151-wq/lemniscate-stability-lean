import SolitonClassification.Limits.EllipticSubsequence
import SolitonClassification.Limits.FrequencyCeiling

/-! # Embeddedness tests using only measured length or the inflection count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- A second circuit raises the length threshold by an amount detected
by the minimum stress. -/
theorem embedded_by_length {δ K : ℝ} (d : 0<δ)
    (k : K<(8+4*δ)/omega0) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) → p.length≤K → p.Simple := by
  apply by_large_sequence
  intro p h b
  push Not at b
  obtain ⟨φ,Y,W,L,_,a,l,e,v⟩ := elliptic_subsequence d h (fun n => (b n).1)
    ⟨K,Eventually.of_forall fun n => (b n).2.1⟩
  obtain ⟨q,m⟩ := (Profile.closed_trace a l).ellipse_moments e
  have u := obstructed_turns a l e m (fun n => (b (φ n)).2.2)
  have i : L≤K := le_of_tendsto l (Eventually.of_forall fun n => (b (φ n)).2.1)
  have t : L*omega0=(q:ℝ)*ovalMoment (ratio Y) 1 := by
    rw [m.length,mul_right_comm,div_mul_cancel₀ _ omega0_pos.ne']
  have r := (lt_div_iff₀ omega0_pos).mp (i.trans_lt k)
  rw [t] at r
  have j := perimeter_secant (Ioc_subset_Icc_self e.ratio_bounds)
  linarith [mul_le_mul_of_nonneg_right u (show 0≤ovalMoment (ratio Y) 1 by linarith)]

theorem embedded_by_count {δ B : ℝ} (d : 0<δ)
    (k : B<4*(1+δ)*kappaStar) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) →
      p.periodInflections≤B → p.Simple := by
  apply by_large_sequence
  intro p h b
  push Not at b
  have v := fun n => (b n).1
  obtain ⟨φ,Y,W,L,_,a,l,e,f⟩ := elliptic_subsequence d h v
    (period_bounded d h v (fun n => (b n).2.1))
  obtain ⟨q,m,c,_⟩ := a.ellipse_counts (norm_pos_iff.mp e.1) l
  have u := obstructed_turns a l e m (fun n => (b (φ n)).2.2)
  have i : 2*q*(1+ratio Y^2)*kappaStar≤B :=
    le_of_tendsto c.changes (Eventually.of_forall fun n => (b (φ n)).2.1)
  apply k.not_ge
  refine le_trans ?_ i
  have j := kappa_pos
  gcongr
  linarith

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.embedded_by_length
#print axioms ClosedSimilarity.Limits.embedded_by_count
