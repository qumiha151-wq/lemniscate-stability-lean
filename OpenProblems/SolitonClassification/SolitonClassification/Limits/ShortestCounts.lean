import SolitonClassification.Limits.InflectionCeiling

/-! # Shortest-length rigidity for both counting conventions and absolute turning -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem inflections_diverge {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop) :
    Tendsto (fun n => ((p n).zerosOn 0 (p n).length (crossings (p n).c.k)).ncard)
      atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨K,k⟩ := stress_from_inflections b
  filter_upwards [h.eventually (eventually_gt_atTop K)] with n i
  exact (lt_of_not_ge (fun a => i.not_ge (k _ a))).le

theorem shortest_inflections {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 minLength)) :
    Tendsto (fun n => (p n).periodInflections) atTop (𝓝 kappaStar) := by
  apply tendsto_order.mpr
  constructor
  · intro b i
    obtain ⟨R,r⟩ := lower_inflections i
    exact (h.eventually (eventually_ge_atTop R)).mono fun _ g => r _ g
  intro b i
  let ε := (b-kappaStar)/2
  obtain ⟨R,r⟩ := inflection_ceiling (show 0<ε by unfold ε;linarith)
  have c : Continuous (fun x => quadraticCeiling x+ε) := by unfold quadraticCeiling allowance;fun_prop
  have u : quadraticCeiling minLength+ε<b := by
    simp only [quadraticCeiling,allowance,sub_self,zero_div,zero_pow (by decide : (2:ℕ)≠0),
      add_zero,mul_one,ε]
    linarith
  filter_upwards [h.eventually (eventually_ge_atTop R),
    (c.continuousAt.tendsto.comp l).eventually_lt_const u] with n j k
  exact (r _ j).trans k

theorem shortest_counts {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 minLength)) :
    ArcLimits p (fun _ => 0) (fun n => (p n).length) kappaStar := by
  obtain ⟨C,_,g⟩ := arc_estimates
  have v : Tendsto (fun n => mesh (p n).H) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mesh,neg_div] using
      (tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)).comp h
  have e : Tendsto (fun n => C*(1/(p n).H+mesh (p n).H*((p n).length-0))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div,zero_mul,zero_add,mul_zero,sub_zero] using
      ((tendsto_inv_atTop_zero.comp h).add (v.mul l)).const_mul C
  have a := (h.eventually (eventually_ge_atTop 1)).mono
    fun n i => g (p n) i 0 (p n).length (p n).length_pos.le
  have j := shortest_inflections h l
  have m : Tendsto (fun n => (p n).arcFrequency 0 (p n).length) atTop (𝓝 kappaStar) := by
    apply tendsto_of_vanishing_error j e
    exact a.mono fun n i => by rw [abs_sub_comm];exact i.crossing_count.2
  exact ⟨j,tendsto_of_vanishing_error m e (a.mono fun _ i => i.distinct_count.2),
    tendsto_of_vanishing_error (m.const_mul π) e (a.mono fun _ i => i.turning)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.inflections_diverge
#print axioms ClosedSimilarity.Limits.shortest_counts
