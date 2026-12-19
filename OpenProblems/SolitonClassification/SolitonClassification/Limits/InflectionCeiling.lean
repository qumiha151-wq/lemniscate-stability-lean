import SolitonClassification.Limits.FrequencyCeiling
import SolitonClassification.Limits.StrongInflections

/-! # Uniform inflection bounds for closed periods of arbitrary lengths -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem inflection_linear :
    ∃ C : ℝ, 0<C ∧ ∀ p : Profile, 1≤p.H → 1≤p.length →
      p.periodInflections≤C*p.length := by
  obtain ⟨B,b,d⟩ := arc_estimates
  have u := cycle_pos
  refine ⟨√2/cycle+2*B,by positivity,fun p h l => ?_⟩
  have e := (abs_le.mp (d _ h _ _ p.length_pos.le).crossing_count.2).2
  have i := intervalIntegral.integral_mono_on (μ:=volume)
    p.length_pos.le (p.slow.w_c.sqrt.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun x _ => Real.sqrt_le_one.mpr (p.slow_unit x))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at i
  have j := mul_le_mul_of_nonneg_left i (by positivity : 0≤√2/cycle)
  have v : 1/p.H+mesh p.H*p.length ≤ 2*p.length := by
    linarith [(div_le_one p.Hp).mpr h,
      mul_le_of_le_one_left p.length_pos.le (p.windowData h).small]
  rw [p.frequency_eq] at e
  unfold Profile.periodInflections Profile.inflections Profile.normalizedCount
  linarith [mul_le_mul_of_nonneg_left v b.le]

theorem quadratic_dominates {C : ℝ} (c : 0<C) :
    ∃ K, ∀ L≥K, C*L≤quadraticCeiling L := by
  let B := (1-γ)*(2*halfTime)
  have p : 0<B := allowance_pos
  have j := kappa_pos
  have m : 0<minLength := by unfold minLength;have := half_pos;have := D_pos;positivity
  refine ⟨minLength+max 1 (C*(minLength+B)/kappaStar)*B,fun L l => ?_⟩
  have k : max 1 (C*(minLength+B)/kappaStar)≤allowance L := by
    rw [allowance,le_div_iff₀ p]
    linarith
  obtain ⟨a,b⟩ := max_le_iff.mp k
  have d : C*(minLength+B)≤allowance L*kappaStar := (div_le_iff₀ j).mp b
  have f : L ≤ (minLength+B)*allowance L := by
    have r : allowance L*B=L-minLength := allowance_eq L
    linarith [le_mul_of_one_le_right m.le a]
  unfold quadraticCeiling
  linarith [mul_le_mul_of_nonneg_left f c.le,
    mul_le_mul_of_nonneg_right d (zero_le_one.trans a)]

theorem inflection_ceiling {ε : ℝ} (e : 0<ε) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H →
      p.periodInflections<quadraticCeiling p.length+ε := by
  obtain ⟨C,c,r⟩ := inflection_linear
  obtain ⟨K,g⟩ := quadratic_dominates c
  apply by_large_sequence
  intro p h w
  push Not at w
  have b : ∀ᶠ n in atTop, (p n).length∈Icc (0:ℝ) (max 1 K) := by
    filter_upwards [h.eventually (eventually_ge_atTop 1)] with n i
    refine ⟨(p n).length_pos.le,?_⟩
    by_contra! j
    obtain ⟨l,k⟩ := max_lt_iff.mp j
    linarith [g _ k.le,r _ i l.le,w n]
  obtain ⟨L,_,u,j,l⟩ := isCompact_Icc.tendsto_subseq'
    (x:=fun n => (p n).length) b.frequently
  obtain ⟨v,i,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp j.tendsto_atTop)
  have d : Tendsto (fun n => (p (u (v n))).length) atTop (𝓝 L) := l.comp i.tendsto_atTop
  have z := a.measured (tendsto_const_nhds (x:=(0:ℝ))) d
    (Eventually.of_forall fun n => (p (u (v n))).length_pos.le)
  have t : Continuous (fun x : ℝ => quadraticCeiling x+ε) := by
    unfold quadraticCeiling allowance;fun_prop
  have k : quadraticCeiling L+ε≤frequency W 0 L :=
    le_of_tendsto_of_tendsto (t.continuousAt.tendsto.comp d) z.changes
      (Eventually.of_forall fun n => w (u (v n)))
  linarith [(Profile.closed_trace a d).frequency_ceiling (Profile.full_trace a)]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.inflection_ceiling
