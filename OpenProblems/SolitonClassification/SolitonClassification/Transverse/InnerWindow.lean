import SolitonClassification.Transverse.TinyPast

/-! # Extraction of tip states and the fixed-time limit equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport

theorem Tiny.ball {a : Phase} (j : Tiny a) : a ∈ Metric.closedBall (0:Phase) 2 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact j.k.trans (by norm_num)
  · exact j.v.trans (by norm_num)
  · exact j.f.trans (by norm_num)
  · change |a 3| ≤ 2
    exact abs_le.mpr ⟨by linarith only [j.g.1],j.g.2⟩

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem extract_tip :
    ∃ a : Phase, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun n => (f.p (j n)).innerState 0) atTop (𝓝 a) := by
  obtain ⟨a,_,j,i,r⟩ := (isCompact_closedBall (0:Phase) 2).tendsto_subseq
    (fun n => (f.p n).first_tiny.ball)
  exact ⟨a,j,i,r⟩

theorem inner_limit {a : Phase} (g : Tendsto (fun n => (f.p n).innerState 0) atTop (𝓝 a))
    (t : ℝ) : Tendsto (fun n => (f.p n).innerState t) atTop (𝓝 (solution 0 a t)) := by
  have v := (continuous_solution.tendsto (t,0,a)).comp
    (tendsto_const_nhds.prodMk_nhds (f.layer_zero.prodMk_nhds g))
  exact v.congr fun n => (congrFun (f.p n).inner_eq t).symm

theorem past_bound {t : ℝ} (b : t ≤ 0) : ∀ᶠ n in atTop, Tiny ((f.p n).innerState t) := by
  filter_upwards [f.radius_cubed.eventually (eventually_ge_atTop (2*L^3)),
    (f.slow_inner t).eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/4 < 0))] with n l j
  have u : (f.p n).innerTime t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg b (pow_nonneg (f.p n).z.pos.le _)
  have r := pow_pos (f.p n).z.pos 3
  have z : 3*(f.p n).z.R^3/4 ≤ (f.p n).markTime t := by
    unfold Trip.markTime Run.time
    linarith only [mul_lt_mul_of_pos_left j r]
  refine (f.p n).tiny_at ⟨by linarith only [l,r,z],?_⟩ z
  exact mul_le_of_le_one_right r.le (by linarith only [u])

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.inner_limit
#print axioms ClosedSimilarity.Limits.Ray.Series.past_bound
