import SolitonClassification.Transverse.SampleFields

/-! # The longitudinal projection stays invertible in the limit along every sequence of samples -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem horizontal_identity {b : ℝ} (j : b ∈ Icc 0 rightTime) :
    (1-γ*b)^2 + 6*γ*(-density b)^2 = 1 := by
  have h := height_nn (show b ∈ Icc 0 endTime from ⟨j.1,j.2.trans right_end.le⟩)
  rw [neg_sq,density,div_pow,Real.sq_sqrt (by positivity),waveHeight]
  ring

namespace Series

variable {L q c : ℝ} (f : Series L q c)
variable {u : ℕ → ℝ} {b : ℝ}

theorem scale_sq : Tendsto (fun n => (f.p n).z.R^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp f.scale

theorem horizontal_limit (i : ∀ n, u n ∈ Icc 0 rightTime) (g : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => (f.p n).horizontalEnergy (u n)) atTop (𝓝 1) := by
  have j := isClosed_Icc.mem_of_tendsto g (Eventually.of_forall i)
  have v := ((f.fields i g).1.pow 2).add (((f.root_sample i g).pow 2).const_mul (6*γ))
  rw [horizontal_identity j] at v
  exact v

theorem negligible_tilt (i : ∀ n, u n ∈ Icc 0 (f.p n).t) :
    Tendsto (fun n => (f.p n).z.R^2*((f.p n).tensor (u n)).im) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := uniform_cost
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (f.scale_sq.const_div_atTop (tensorCost c C))
  filter_upwards [f.floors] with n k
  exact (f.p n).tilt h k (i n).1 (i n).2

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.horizontal_limit
#print axioms ClosedSimilarity.Limits.Ray.Series.negligible_tilt
