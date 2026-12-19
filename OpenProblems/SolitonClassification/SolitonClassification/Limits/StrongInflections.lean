import SolitonClassification.Limits.PositiveStress

/-! # Improved lower bound for all positive-stress closed periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem strong_inflections {b δ : ℝ} (d : 0<δ) (hb : b<2*(1+δ)*kappaStar) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) → b<p.periodInflections := by
  apply by_large_sequence
  intro p h k
  push Not at k
  obtain ⟨K,j⟩ := period_bounded d h (fun n => (k n).1) (fun n => (k n).2)
  obtain ⟨L,_,u,f,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=K)).tendsto_subseq'
    (x:=fun n => (p n).length) (j.mono fun n m => ⟨(p n).length_pos.le,m⟩).frequently
  obtain ⟨v,r,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp f.tendsto_atTop)
  have l' : Tendsto (fun n => (p (u (v n))).length) atTop (𝓝 L) := l.comp r.tendsto_atTop
  obtain ⟨e,i⟩ := a.positive_ellipse d (fun n => (k (u (v n))).1)
  obtain ⟨q,m,b',_⟩ := a.ellipse_counts (norm_pos_iff.mp e.1) l'
  have t : 2*q*(1+ratio Y^2)*kappaStar≤b :=
    le_of_tendsto b'.changes (Eventually.of_forall fun n => (k (u (v n))).2)
  apply hb.not_ge
  refine le_trans ?_ t
  have g := kappa_pos
  have w : 1≤(q:ℝ) := by exact_mod_cast m.positive
  gcongr
  linarith

/-- A bounded number of sign changes rules out unbounded peak stress. -/
theorem stress_from_inflections (n : ℕ) :
    ∃ K : ℝ, ∀ p : Profile,
      (p.zerosOn 0 p.length (crossings p.c.k)).ncard≤n → p.H≤K := by
  obtain ⟨R,r⟩ := lower_inflections (show kappaStar/2<kappaStar by linarith [kappa_pos])
  refine ⟨max R (n/(kappaStar/2)),fun p h => ?_⟩
  rcases lt_or_ge p.H R with i|i
  · exact i.le.trans (le_max_left _ _)
  have e := r p i
  rw [Profile.periodInflections,Profile.inflections,Profile.normalizedCount,
    lt_div_iff₀ p.Hp,mul_comm] at e
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (by have := kappa_pos;positivity)]
  exact e.le.trans (by exact_mod_cast h)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.strong_inflections
#print axioms ClosedSimilarity.Limits.stress_from_inflections
