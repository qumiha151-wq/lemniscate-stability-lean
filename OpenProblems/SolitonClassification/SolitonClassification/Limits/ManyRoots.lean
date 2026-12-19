import SolitonClassification.Limits.SmallRational

/-! # All sufficiently large reduced denominators and an arbitrarily high stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem high_minimum {δ : ℝ} (d : δ<1) :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → δ<p.minimumStress := by
  apply by_large_sequence
  intro p h b
  push Not at b
  obtain ⟨_,_,_,v⟩ := two_collapse h (fun n => (b n).1)
  obtain ⟨n,j⟩ := (v.eventually_const_lt d).exists
  exact j.not_ge (b n).2

theorem many_roots (R : ℝ) {m : ℤ} (i : m≠0) {δ : ℝ} (d : δ<1) :
    ∀ᶠ n : ℕ in atTop, IsCoprime (n:ℤ) m →
      ∃ p : Profile, R<p.H ∧ δ<p.minimumStress ∧ RealCycle p n m := by
  obtain ⟨C,k⟩ := high_minimum d
  obtain ⟨ε,b,j⟩ := rational_returns (max R C)
  have l : Tendsto (fun n : ℕ => (m:ℝ)*(2*π)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (Metric.ball_mem_nhds (0:ℝ) b),
    eventually_gt_atTop (0:ℕ)] with n a v
  intro o
  have w : (n:ℝ)≠0 := by positivity
  have y : (m:ℝ)≠0 := by exact_mod_cast i
  have q : (m:ℝ)*(2*π)/n≠0 := div_ne_zero (mul_ne_zero y (by positivity)) w
  obtain ⟨p,z,t⟩ := j _ q (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using a) n m v o (mul_div_cancel₀ _ w)
  exact ⟨p,(le_max_left _ _).trans_lt z,k p ((le_max_right _ _).trans z.le) t.two,t⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.high_minimum
#print axioms ClosedSimilarity.Limits.Branch.many_roots
