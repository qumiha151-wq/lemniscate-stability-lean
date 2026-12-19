import SolitonClassification.Limits.NoWrap

/-! # Convergence of real lifts confined to one open revolution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem confined_lift {f : ℝ → ℝ} (c : Continuous f) (z : f 0=0)
    (h : ∀ t∈Icc (0:ℝ) 1, spin (f t)≠ -1) :
    f 1∈Icc (-π) π := by
  have v := pi_pos
  constructor
  · by_contra! i
    obtain ⟨x,j,m⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
      (show -π∈Icc (f 1) (f 0) from ⟨by linarith,by linarith⟩)
    exact h x j (by rw [m,spin_minus_pi])
  by_contra! i
  obtain ⟨x,j,m⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show π∈Icc (f 0) (f 1) from ⟨by linarith,by linarith⟩)
  exact h x j (by rw [m,spin_pi])

theorem lift_convergence {x : ℕ → ℝ} {y : ℝ}
    (k : ∀ᶠ n in atTop, x n-y∈Icc (-π) π)
    (s : Tendsto (fun n => spin (x n)) atTop (𝓝 (spin y))) :
    Tendsto x atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  by_contra m
  obtain ⟨φ,i,v⟩ := extraction_of_frequently_atTop ((not_eventually.mp m).and_eventually k)
  obtain ⟨t,l,ψ,j,w⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).2)
  have u := i.tendsto_atTop.comp j.tendsto_atTop
  have a := ((spin_c.tendsto _).comp w).mul_const (spin y)
  simp only [Function.comp_def,spin_sub] at a
  have b := tendsto_nhds_unique a (s.comp u)
  have r := mul_right_cancel₀ (norm_ne_zero_iff.mp ((spin_unit y).trans_ne one_ne_zero))
    (b.trans (one_mul _).symm)
  have g := spin_eq_one_near (by linarith [pi_pos,l.1]) (by linarith [pi_pos,l.2]) r
  rw [g] at w
  obtain ⟨n,d⟩ := ((Metric.tendsto_nhds.mp w) ε h).exists
  exact (v (ψ n)).1 (by simpa only [Function.comp_def,Real.dist_eq,sub_zero] using d)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.lift_convergence
