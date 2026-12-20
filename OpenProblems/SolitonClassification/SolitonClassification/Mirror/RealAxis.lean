import SolitonClassification.Mirror.TurnDetection

/-! # Nonvanishing of the corrected real coefficient at both high and low marks -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable {σ a : ℝ} (h : Sign σ) (i : Axis a)
include h i

theorem real_end_nonzero (n : ℕ) :
    realSeries (elapsedAt n a,orient σ (endpoint n a)) ⊤≠0 := by
  rw [realSeries_top]
  change axisMass n a*f₀ 0 (σ*(-D*axisValue n a))≠0
  rw [f₀,mul_pow,h.sq,one_mul,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  exact mul_ne_zero (axis_pos i.1 n).2.ne' (axis_factor i.1 i.2.1 n)

theorem real_late {n : ℕ} {H : Data ℝ} {Z : Path State}
    (k : H ⊤=elapsedAt n a) (w : slice Z ⊤ 1=orient σ (endpoint n a)) :
    ∀ᶠ j : ℕ in atTop, Hits.realEnd j (H j) (slice Z j 1)≠0 ∧
      |rotation (slice Z j)-angleGoal σ n|<π := by
  have t : Tendsto (fun j : ℕ => slice Z j 1) atTop (𝓝 (orient σ (endpoint n a))) := by
    rw [←w]
    exact (Z.continuous.tendsto _).comp
      (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)
  have c : Tendsto (fun j : ℕ => H j) atTop (𝓝 (elapsedAt n a)) := by
    rw [←k]
    exact (H.continuous.tendsto _).comp ENat.tendsto_natCast_nhds_top
  have p : ContDiffAt ℝ ∞ realSeries (elapsedAt n a,orient σ (endpoint n a)) :=
    realSeries_cd (axis_pos i.1 n).2
  have v := (p.continuousAt.tendsto.comp (c.prodMk_nhds t)).eval ENat.tendsto_natCast_nhds_top
  have e := t.snd_nhds.fst_nhds.snd_nhds.const_mul 2
  rw [show 2*(orient σ (endpoint n a)).2.1.2=angleGoal σ n by
    simp only [orient,endpoint,angleGoal];ring] at e
  filter_upwards [v.eventually_ne (real_end_nonzero h i n),
    e.eventually (Metric.ball_mem_nhds _ pi_pos)] with j g r
  rw [Real.dist_eq] at r
  exact ⟨by simpa only [Function.comp_apply,realSeries_count] using! g,r⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.real_late
