import SolitonClassification.Ray.DiameterArcs

/-! # Limits at varying points of the incoming half of a period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def model (x : ℝ × ℂ) : ℂ × ℂ :=
  (((1-γ*x.1:ℝ):ℂ)*x.2,-(((waveHeight x.1:ℝ):ℂ)*x.2))

theorem model_cont : Continuous model := by unfold model waveHeight;fun_prop

theorem model_center (u : ℝ) : model ((1+u)*center,1) = wave u := by
  have p := γ_pos
  have a : 1-γ*((1+u)*center) = -u := by unfold center; field_simp;ring
  have b : waveHeight ((1+u)*center) = topHeight*(1-u^2) := by
    unfold waveHeight topHeight center
    field_simp
    ring
  simp [model,wave,a,b]

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem sample_limit {j : ℕ → ℕ} (m : Tendsto j atTop atTop) {t : ℕ → ℝ} {s : ℝ}
    (d : ∀ n, t n ∈ Icc 0 endTime) (l : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => ((f.p (j n)).z.motion.Y (t n),(f.p (j n)).z.motion.W (t n)))
      atTop (𝓝 (model (s,1))) := by
  have y := (model_cont.tendsto (s,1)).comp (l.prodMk_nhds (f.direction.comp m))
  apply tendsto_of_tendsto_of_dist y
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨H,g⟩ := Run.return_limit L q c e
  filter_upwards [(f.scale.comp m).eventually (eventually_ge_atTop H)] with n b
  obtain ⟨x,y⟩ := g _ b _ (d n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Prod.dist_eq]
  simp only [Function.comp_apply,model,dist_eq_norm,sub_neg_eq_add]
  exact max_lt x y

theorem second_limit :
    TendstoUniformlyOn (fun n => (f.p n).second) wave atTop (Icc (-1) 1) := by
  apply reflect_uniform _ (fun n => (f.p n).second_flip) wave_flip
  apply sampled_uniform isCompact_Icc (show Continuous wave by unfold wave; fun_prop).continuousOn
  intro j m a _ s h g
  have i (n) : (1+s n)*(f.p (j n)).t ∈ Icc 0 endTime := by
    have b := (f.p (j n)).times
    have c := left_pos.trans_le b.1
    refine ⟨mul_nonneg (by linarith only [(h n).1]) c.le,?_⟩
    exact (mul_le_of_le_one_left c.le (by linarith only [(h n).2])).trans (b.2.trans right_end.le)
  rw [← model_center]
  simp only [Trip.second_eq]
  exact f.sample_limit m i ((g.const_add 1).mul (f.terminal.comp m))

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.second_limit
