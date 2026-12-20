import SolitonClassification.Transverse.ReadCross

/-! # A uniform height formula through the small-stress endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)
variable {u : ℕ → ℝ} {b : ℝ}

theorem joint_height {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a))
    (i : ∀ n, u n ∈ Icc 0 (f.p n).t) (g : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => ((f.p n).rootVector (u n)).re*(f.p n).scaledCross (u n))
      atTop (𝓝 (-density b*a)) := by
  have k (n) := (f.p n).early _ (i n)
  have z := f.root_sample k g
  have h := isClosed_Icc.mem_of_tendsto g (Eventually.of_forall k)
  rcases h.1.eq_or_lt with e|e
  · obtain ⟨C,d⟩ := uniform_cost
    subst b
    have y : density 0 = 0 := by simp [density,waveHeight]
    rw [y,neg_zero] at z
    rw [y,neg_zero,zero_mul,tendsto_zero_iff_abs_tendsto_zero]
    have m := z.abs.mul_const (crossCost c C+2)
    rw [abs_zero,zero_mul] at m
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ m
    filter_upwards [f.floors] with n j
    rw [Function.comp_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left ((f.p n).bounded_cross d j (k n)) (abs_nonneg _)
  exact z.mul (f.at_positive o i g e)

theorem height_limit {a : ℝ} (o : Tendsto (fun n => (f.p n).offset) atTop (𝓝 a))
    (i : ∀ n, u n ∈ Icc 0 (f.p n).t) (g : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => (f.p n).height (u n)) atTop (𝓝 (6*γ*(-density b*a))) := by
  have k (n) := (f.p n).early _ (i n)
  have v := f.horizontal_limit k g
  have w := (((f.fields k g).1.mul (f.negligible_tilt i)).div_const 2).add
    ((f.joint_height o i g).const_mul (6*γ))
  have d := w.div v one_ne_zero
  rw [mul_zero,zero_div,zero_add,div_one] at d
  apply d.congr'
  filter_upwards [v.eventually (lt_mem_nhds zero_lt_one)] with n h
  simp only [Pi.div_apply]
  rw [← mul_assoc (6*γ),← (f.p n).read_height,mul_div_cancel_left₀ _ h.ne']

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.height_limit
