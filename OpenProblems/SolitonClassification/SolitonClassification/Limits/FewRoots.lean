import SolitonClassification.Limits.FirstWindow

/-! # An O(1/H) support length whenever the physical number of zeros is bounded -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem few_roots {N : ℝ} (j : 0<N) :
    ∃ C R : ℝ, 0<C ∧ ∀ p : Profile, R≤p.H →
      ∀ u, p.SupportLap u → p.inflections 0 u≤N/p.H → u≤C/p.H := by
  obtain ⟨C,c,g⟩ := arc_estimates
  let D := 1/cycle
  let s := (1/2)/Profile.universal
  let K := (N+C)/(D/2)
  have d : 0<D := one_div_pos.mpr cycle_pos
  have w : 0<s := div_pos (by norm_num) (zero_lt_one.trans_le Profile.universal_large)
  have k : 0<K := by unfold K;positivity
  refine ⟨K,?_⟩
  suffices ∃ R, ∀ p : Profile, R≤p.H → ∀ u,
      p.SupportLap u → p.inflections 0 u≤N/p.H → u≤K/p.H by
    obtain ⟨R,r⟩ := this
    exact ⟨R,k,r⟩
  apply by_large_sequence
  intro p h f
  push Not at f
  choose u l v b using f
  have r : Tendsto (fun n => C*mesh (p n).H) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mesh,neg_div,mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)).comp h).const_mul C
  have y := tendsto_const_nhds.div_atTop (a:=K) h
  obtain ⟨n,i,o,a⟩ := ((h.eventually (eventually_ge_atTop 1)).and
    ((r.eventually_lt_const (_root_.half_pos d)).and (y.eventually_lt_const w))).exists
  let t := min s (u n)
  have z : 0≤t := le_min w.le (l n).positive.le
  have w₁ : Profile.universal*t≤1/2 := by
    rw [mul_comm,←le_div_iff₀ (zero_lt_one.trans_le Profile.universal_large)]
    exact min_le_left _ _
  have m : D*t≤(p n).arcFrequency 0 t := (p n).initial_rate i z w₁
  have e := (p n).subinflections i (l n)
    (show t≤0+u n by rw [zero_add];exact min_le_right _ _) 0
  rw [zero_add] at e
  have q := (abs_le.mp (g _ i 0 t z).crossing_count.2).1
  have Q : (D/2)*t≤(N+C)/(p n).H := by
    unfold Profile.inflections Profile.normalizedCount at e
    rw [mul_add,←mul_div_assoc,mul_one,sub_zero] at q
    rw [add_div]
    linarith only [m,q,mul_le_mul_of_nonneg_right o.le z,e.trans (v n)]
  have B : t≤K/(p n).H := by
    unfold K
    rw [div_right_comm,le_div_iff₀ (_root_.half_pos d),mul_comm]
    exact Q
  exact (lt_min a (b n)).not_ge B

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.few_roots
