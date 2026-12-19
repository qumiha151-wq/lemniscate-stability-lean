import SolitonClassification.Limits.FewRoots

/-! # The two-inflection exception necessarily collapses to a circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem few_collapse {p : ℕ → Profile} {u : ℕ → ℝ}
    (b : ∀ n, (p n).SupportLap (u n))
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    {N : ℝ} (j : 0<N) (v : ∀ n, (p n).inflections 0 (u n)≤N/(p n).H) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto (fun n => (p n).minimumStress) atTop (𝓝 1) := by
  obtain ⟨C,R,_,f⟩ := few_roots j
  have k : Tendsto u atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun n => (b n).positive.le)
    ((h.eventually (eventually_ge_atTop R)).mono fun n a => f _ a _ (b n) (v n))
    (tendsto_const_nhds.div_atTop (a:=C) h)
  refine ⟨k,?_⟩
  have m := (k.const_mul Profile.universal).const_sub 1
  rw [mul_zero,sub_zero] at m
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' m tendsto_const_nhds
  · exact (h.eventually (eventually_ge_atTop 1)).mono fun n i => (p n).minimum_loss i (b n)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨t,_,i,_⟩ := (p n).least_stress
  exact i.symm.trans_le ((p n).slow_unit t)

theorem two_collapse {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop) (b : ∀ n, (p n).TwoRoots) :
    ∃ u : ℕ → ℝ, (∀ n, (p n).SupportLap (u n)) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n => (p n).minimumStress) atTop (𝓝 1) := by
  choose u j i using b
  refine ⟨u,j,few_collapse j h (show (0:ℝ)<2 by norm_num) (fun n => ?_)⟩
  rw [Profile.inflections,Profile.normalizedCount,i,Nat.cast_ofNat]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.two_collapse
