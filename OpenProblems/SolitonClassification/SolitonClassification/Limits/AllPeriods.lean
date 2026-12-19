import SolitonClassification.Limits.UnifiedExcess

/-! # A global cubic upper envelope for physical bending energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Profile.energy_le_length (p : Profile) : p.energy≤p.length := by
  have i := p.primitive_bound (0+p.length) 0
  rw [Real.dist_eq,Real.dist_eq,p.integral,zero_add,sub_zero,
    abs_of_nonneg p.energy_nn,abs_of_pos p.length_pos] at i
  exact i

theorem ceiling_dominates_length : ∃ K, ∀ L≥K, L≤cubicCeiling L := by
  let B := (1-γ)*(2*halfTime)
  have p : 0<B := allowance_pos
  have m : 0<minLength := by unfold minLength;have := half_pos; have := D_pos; positivity
  refine ⟨minLength+max 1 ((minLength+B)/minEnergy)*B,fun L l => ?_⟩
  have k : max 1 ((minLength+B)/minEnergy)≤allowance L := by
    rw [allowance,le_div_iff₀ p]
    linarith
  obtain ⟨j,v⟩ := max_le_iff.mp k
  have d : minLength+B≤allowance L*minEnergy := (div_le_iff₀ minEnergy_pos).mp v
  have f : L ≤ (minLength+B)*allowance L := by
    have r : allowance L*B=L-minLength := allowance_eq L
    linarith [le_mul_of_one_le_right m.le j]
  refine f.trans ((mul_le_mul_of_nonneg_right d (zero_le_one.trans j)).trans ?_)
  unfold cubicCeiling
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j (by decide : (2:ℕ)≤3))
    minEnergy_pos.le,minEnergy_pos]

theorem energy_ceiling {ε : ℝ} (e : 0<ε) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → p.energy<cubicCeiling p.length+ε := by
  obtain ⟨K,g⟩ := ceiling_dominates_length
  apply by_large_sequence
  intro p h w
  push Not at w
  have b (n) : (p n).length≤K := by
    by_contra! j
    linarith [g _ j.le,(p n).energy_le_length,w n]
  obtain ⟨L,_,u,j,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=K)).tendsto_subseq
    (x:=fun n => (p n).length) (fun n => ⟨(p n).length_pos.le,b n⟩)
  obtain ⟨v,i,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp j.tendsto_atTop)
  have d : Tendsto (fun n => (p (u (v n))).length) atTop (𝓝 L) := l.comp i.tendsto_atTop
  have r : Continuous (fun x : ℝ => cubicCeiling x+ε) := by
    unfold cubicCeiling allowance;fun_prop
  have t : cubicCeiling L+ε≤mass W L :=
    le_of_tendsto_of_tendsto (r.continuousAt.tendsto.comp d) (Profile.energy_limit a d)
      (Eventually.of_forall fun n => w (u (v n)))
  linarith [(a.cubic_all d).2]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.energy_le_length
#print axioms ClosedSimilarity.Limits.ceiling_dominates_length
#print axioms ClosedSimilarity.Limits.energy_ceiling
