import SolitonClassification.Transverse.CrossBound

/-! # Taking square-root stress samples even at the vanishing end -/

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

theorem fields (i : ∀ n, u n ∈ Icc 0 rightTime) (g : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => ((f.p n).flow.Y (u n)).re) atTop (𝓝 (1-γ*b)) ∧
    Tendsto (fun n => (f.p n).flow.W (u n)) atTop (𝓝 (-((waveHeight b):ℂ))) := by
  have a := f.sample_limit (j := id) tendsto_id
    (fun n => show u n ∈ Icc 0 endTime from ⟨(i n).1,(i n).2.trans right_end.le⟩) g
  simp only [model,mul_one,id] at a
  refine ⟨?_,a.snd_nhds⟩
  simpa only [Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp a.fst_nhds

theorem root_sample (i : ∀ n, u n ∈ Icc 0 rightTime) (g : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => ((f.p n).rootVector (u n)).re) atTop (𝓝 (-density b)) := by
  have j := isClosed_Icc.mem_of_tendsto g (Eventually.of_forall i)
  have z := height_nn (show b ∈ Icc 0 endTime from ⟨j.1,j.2.trans right_end.le⟩)
  have d := (f.fields i g).2
  have w := d.norm
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z] at w
  have r : Tendsto (fun n => (f.p n).flow.r (u n)) atTop (𝓝 √(2*waveHeight b)) :=
    (w.const_mul 2).sqrt
  rcases z.eq_or_lt with h | h
  · have l := r.div_const 2
    rw [← h,mul_zero,Real.sqrt_zero,zero_div] at l
    have v : Tendsto (fun n => (f.p n).rootVector (u n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact l.congr fun n => ((f.p n).root_norm (i n)).symm
    simpa only [Function.comp_def,Complex.zero_re,density,← h,mul_zero,Real.sqrt_zero,zero_div,
      neg_zero] using (Complex.continuous_re.tendsto _).comp v
  have a : √(2*waveHeight b) ≠ 0 := by positivity
  have l := ((Complex.continuous_re.tendsto _).comp d).div r a
  simp only [Complex.neg_re,Complex.ofReal_re] at l
  have e : -(waveHeight b)/√(2*waveHeight b) = -density b := by
    rw [density,div_eq_iff a]
    linarith only [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) z)]
  rw [e] at l
  exact l.congr fun n => by rw [Trip.rootVector,Complex.div_ofReal_re];rfl

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.root_sample
