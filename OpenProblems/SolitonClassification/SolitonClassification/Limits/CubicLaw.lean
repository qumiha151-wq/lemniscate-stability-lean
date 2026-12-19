import SolitonClassification.Limits.MassExcess

/-! # A uniform cubic energy estimate for short actual profiles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem near_energy {K ε : ℝ} (k : K<4*halfTime) (e : 0<ε) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → p.length≤K →
      p.energy < minEnergy*(1+allowance p.length^3)+ε := by
  apply by_large_sequence
  intro p h w
  push Not at w
  obtain ⟨L,i,u,j,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=K)).tendsto_subseq
    (x:=fun n => (p n).length) (fun n => ⟨(p n).length_pos.le,(w n).1⟩)
  obtain ⟨v,b,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp j.tendsto_atTop)
  have d : Tendsto (fun n => (p (u (v n))).length) atTop (𝓝 L) := l.comp b.tendsto_atTop
  have g := Profile.closed_trace a d
  have z : Chain Y W := ((Profile.full_trace a).ellipse_or_chain).resolve_left
    fun ell => (i.2.trans_lt k).not_ge (g.ellipse_lower ell)
  have r : Continuous (fun x : ℝ => minEnergy*(1+allowance x^3)+ε) := by
    unfold allowance;fun_prop
  have t : minEnergy*(1+allowance L^3)+ε ≤ mass W L :=
    le_of_tendsto_of_tendsto (r.continuousAt.tendsto.comp d) (Profile.energy_limit a d)
      (Eventually.of_forall fun n => (w (u (v n))).2)
  linarith [(z.cubic g).2.1]

/-- On any fixed short length window the error tends to zero uniformly,
including for sequences without a prescribed limiting shape. -/
theorem short_energy_window {K ε : ℝ} (k : K<4*halfTime) (e : 0<ε) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → p.length≤K →
      minEnergy-ε<p.energy ∧ p.energy<minEnergy*(1+allowance p.length^3)+ε := by
  obtain ⟨r,h⟩ := lower_energy (show minEnergy-ε<minEnergy by linarith)
  obtain ⟨s,g⟩ := near_energy k e
  exact ⟨max r s,fun p i j => ⟨h p ((le_max_left _ _).trans i),g p ((le_max_right _ _).trans i) j⟩⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.near_energy
#print axioms ClosedSimilarity.Limits.short_energy_window
