import SolitonClassification.Ray.HalfPeak

/-! # Uniform convergence on the return and the value at the moving endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem return_norm :
    TendstoUniformlyOn (fun n => (f.p n).z.motion.w) waveHeight atTop (Icc 0 endTime) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  obtain ⟨H,b⟩ := Run.return_limit L q c e
  filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
  intro t i
  have j := (b _ h _ i).2
  rw [← sub_neg_eq_add] at j
  have w := (abs_norm_sub_norm_le _ _).trans_lt j
  rw [norm_neg,norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (height_nn i)] at w
  rw [dist_comm,Real.dist_eq]
  exact w

theorem last_stress : Tendsto (fun n => ‖(f.p n).z.motion.W (f.p n).t‖) atTop
    (𝓝 topHeight) := by
  have g : Continuous waveHeight := by unfold waveHeight;fun_prop
  have r := (g.tendsto center).comp f.terminal
  rw [height_mid] at r
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have u : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.return_norm _ u,
    Metric.tendsto_nhds.mp r _ u] with n h j
  have z := (f.p n).times
  have a := h (f.p n).t ⟨left_pos.le.trans z.1,z.2.trans right_end.le⟩
  rw [dist_comm] at a
  exact (dist_triangle _ (waveHeight (f.p n).t) _).trans_lt ((add_lt_add a j).trans_eq
    (add_halves ε))

theorem peak_ratio : Tendsto (fun n => (f.p n).profile.H/(f.p n).z.R^6)
    atTop (𝓝 topHeight) := by
  apply tendsto_order.mpr
  constructor
  · intro b i
    filter_upwards [f.last_stress.eventually (lt_mem_nhds i)] with n h
    exact h.trans_le (f.p n).wave_lower
  intro b i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.return_norm _ (sub_pos.mpr i),
    Metric.tendstoUniformlyOn_iff.mp f.outbound.2 b (top_pos.trans i)] with n h g
  obtain ⟨u,j,w⟩ := (f.p n).peak_point
  rw [w]
  rcases le_total u 1 with l|l
  · simpa only [dist_zero_left] using g u ⟨j.1,l⟩
  have a : u-1 ∈ Icc 0 endTime :=
    ⟨sub_nonneg.mpr l,by linarith only [j.2,(f.p n).times.2,right_end]⟩
  have d := h _ a
  rw [dist_comm,Real.dist_eq,Motion.w,Run.motionW,add_sub_cancel] at d
  linarith only [(abs_lt.mp d).2,height_le (u-1)]

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.peak_ratio
