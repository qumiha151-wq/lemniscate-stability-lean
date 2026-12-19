import SolitonClassification.Limits.UniformInputs

/-! # Strict differentiability works even for arbitrarily small separations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem scaled_mean {ι : Type} {l : Filter ι} {u v : ι → State} {c : ι → ℝ} {z w : State}
    (p : 0<W z) (i : Tendsto u l (𝓝 z)) (j : Tendsto v l (𝓝 z))
    (k : Tendsto (fun t => c t • (u t-v t)) l (𝓝 w))
    (b : ∀ t, ‖c t • (u t-v t)‖≤1) :
    Tendsto (fun t => c t • (mean (u t)-mean (v t))) l (𝓝 (fderiv ℝ mean z w)) := by
  have m : ContDiffAt ℝ 1 mean z := by
    unfold mean triple A B W X Y
    dsimp only [W] at p
    fun_prop (disch := positivity)
  let D := fderiv ℝ mean z
  have a : Tendsto (fun t => c t • (mean (u t)-mean (v t)-D (u t-v t))) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ d
    have r := (m.hasStrictFDerivAt (by norm_num)).isLittleO.bound (_root_.half_pos d)
    filter_upwards [(i.prodMk_nhds j).eventually r] with t g
    rw [dist_zero_right,norm_smul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (norm_nonneg _)) ?_
    rw [mul_left_comm,←norm_smul]
    exact (mul_le_of_le_one_right (_root_.half_pos d).le (b t)).trans_lt (half_lt_self d)
  have y := a.add ((D.continuous.tendsto _).comp k)
  simpa only [Function.comp_def,map_smul,←smul_add,sub_add_cancel,zero_add] using y

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.scaled_mean
