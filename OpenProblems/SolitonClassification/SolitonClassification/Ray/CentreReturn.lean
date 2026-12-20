import SolitonClassification.Ray.GrowingTrips

/-! # The bearing tends to zero and the terminal time tends to the wave centre -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem bearing : Tendsto (fun n => (f.p n).z.β) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨H,g⟩ := Run.uniform_angle L q c left_pos right_end e
  filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
  have a := g _ h _ (f.p n).times
  rw [(f.p n).angle,show π - (f.p n).z.β - π = -(f.p n).z.β by ring,abs_neg] at a
  rwa [Real.dist_eq,sub_zero]

theorem direction : Tendsto (fun n => unitDir (f.p n).z.β) atTop (𝓝 1) := by
  rw [← spin_zero]
  exact (spin_c.tendsto 0).comp f.bearing

theorem terminal : Tendsto (fun n => (f.p n).t) atTop (𝓝 center) := by
  have a : Tendsto (fun n => 1 - γ*(f.p n).t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨H,g⟩ := Run.return_limit L q c (show 0 < ε/2 by positivity)
    filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
    have z := (f.p n).times
    have b := (Complex.abs_re_le_norm _).trans_lt (g _ h _ (show (f.p n).t ∈ Icc 0 endTime
      from ⟨left_pos.le.trans z.1,z.2.trans right_end.le⟩)).1
    rw [Complex.sub_re,Complex.re_ofReal_mul,(f.p n).horizontal,zero_sub,abs_neg,
      abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (f.p n).z.east)] at b
    rw [Real.dist_eq,sub_zero]
    linarith only [b,mul_le_mul_of_nonneg_left (f.p n).z.east (abs_nonneg (1-γ*(f.p n).t))]
  have j := (a.const_sub 1).div_const γ
  rw [sub_zero] at j
  apply j.congr
  intro n
  simp [mul_div_cancel_left₀,γ_pos.ne']

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.terminal
