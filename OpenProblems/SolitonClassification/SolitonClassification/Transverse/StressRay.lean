import SolitonClassification.Transverse.StressDirection

/-! # Uniform control on the stress direction and convergence at every maximizer -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem vanishing_skew (s : ℕ → ℝ) :
    Tendsto (fun n => skew ((f.p n).z.x.S (s n) / ((f.p n).z.R : ℂ)^6)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.outbound.2 (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp f.second_limit (ε/2) (by positivity)] with n a b
  let p := f.p n
  obtain ⟨u,i,e⟩ := p.stress_at (s n)
  change dist (skew (p.z.x.S (s n) / (p.z.R : ℂ)^6)) 0 < ε
  rw [Real.dist_eq,sub_zero,e,abs_of_nonneg (show 0 ≤ skew _ from norm_nonneg _)]
  rcases le_total u 1 with h|h
  · apply (skew_le _ (le_refl 0)).trans_lt
    simpa using (show 2 * dist (0 : ℂ) (p.z.x.force p.z.R u) < ε by
      exact (lt_div_iff₀' (by norm_num : (0:ℝ)<2)).mp (a u ⟨i.1,h⟩))
  have pt : 0 < p.t := left_pos.trans_le p.times.1
  let v := (u-1)/p.t - 1
  have vi : v ∈ Icc (-1 : ℝ) 0 := by
    have ht := i.2
    exact ⟨by dsimp [v]; linarith [div_nonneg (sub_nonneg.mpr h) pt.le],
      sub_nonpos.mpr ((div_le_one pt).mpr (by linarith))⟩
  have c := b v ⟨vi.1,vi.2.trans zero_le_one⟩
  change dist (Ray.wave v) (p.second v) < ε/2 at c
  rw [Prod.dist_eq,max_lt_iff,p.second_eq] at c
  have d := c.2
  have ev : 1 + (1+v)*p.t = u := by dsimp [v]; field_simp; ring
  simp only [Ray.wave,Run.motionW,ev] at d
  apply (skew_le _ (show 0 ≤ topHeight*(1-v^2) from
    mul_nonneg top_pos.le (by nlinarith [vi.1,vi.2]))).trans_lt
  linarith

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.vanishing_skew
