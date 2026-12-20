import SolitonClassification.Ray.ReturnSample

/-! # The limiting path traverses the entire diameter twice with a stress-free first leg -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem wave_nonzero {u : ℝ} (i : u ∈ Ioo (-1:ℝ) 1) : (wave u).2 ≠ 0 := by
  have a : 0 < 1-u^2 := by nlinarith only [mul_pos (sub_pos.mpr i.1) (sub_pos.mpr i.2)]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_pos top_pos a).ne')

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem first_limit :
    TendstoUniformlyOn (fun n => (f.p n).first) diameterLine atTop (Icc (-1) 1) := by
  have b := f.outbound
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp b.1 _ e,
    Metric.tendstoUniformlyOn_iff.mp b.2 _ e] with n j k
  have m (t) (i : t ∈ Icc (0:ℝ) 1) : dist (diameterLine t) ((f.p n).first t) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (j t i) (k t i)
  intro t i
  rcases le_total 0 t with a|a
  · exact m t ⟨a,i.2⟩
  have d := m (-t) ⟨neg_nonneg.mpr a,by linarith only [i.1]⟩
  rwa [diameterLine_flip,Trip.first_flip,flip_dist] at d

theorem return_speed : Tendsto (fun n => 1/(f.p n).t) atTop (𝓝 γ) := by
  have p : 0 < center := left_pos.trans left_center
  have d := (tendsto_const_nhds (x := (1:ℝ))).div f.terminal p.ne'
  rw [show 1/center = γ by simp [center]] at d
  exact d

theorem full_path :
    (∀ n, (f.p n).first 1 = (f.p n).second (-1) ∧
      (f.p n).second 1 = (f.p n).first (-1) ∧
      2*(f.p n).z.R^3 + 2*((f.p n).z.R^3*(f.p n).t) = (f.p n).length) ∧
    TendstoUniformlyOn (fun n => (f.p n).first) diameterLine atTop (Icc (-1) 1) ∧
    TendstoUniformlyOn (fun n => (f.p n).second) wave atTop (Icc (-1) 1) ∧
    Tendsto (fun n => 1/(f.p n).t) atTop (𝓝 γ) ∧
    (∀ u : ℝ, (diameterLine u).2 = 0) ∧ ∀ u ∈ Ioo (-1:ℝ) 1, (wave u).2 ≠ 0 :=
  ⟨fun n => ⟨(f.p n).partition.1,(f.p n).partition.2.1,(f.p n).partition.2.2.1⟩,
    f.first_limit,f.second_limit,f.return_speed,fun _ => rfl,fun _ => wave_nonzero⟩

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.full_path
