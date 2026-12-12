import LengthGrowth.ActualFlow.EndReduced

/-! Pointwise control of a real jet from its two adjacent L² readings.
The interval length does not enter the bound when one endpoint vanishes. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {L : ℝ} {f g : ℝ → ℝ}

private theorem read_diff (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L))
    (hg : ContinuousOn g (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    |(f b)^2 - (f a)^2| ≤ (endNorm L f)^2 + (endNorm L g)^2 := by
  let d (s : ℝ) := 2*f s*g s
  have sub := Icc_subset_Icc ha hb
  have hc : ContinuousOn d (Icc a b) :=
    ((continuousOn_const.mul hf).mul hg).mono sub
  have hder (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun s => (f s)^2) (d x) x := by
    apply ((hd x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩).pow 2).congr_deriv
    simp [d]
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((hf.pow 2).mono sub) hder (hc.intervalIntegrable_of_Icc hab)
  have hi : IntervalIntegrable (fun s => (f s)^2) volume 0 L :=
    (hf.pow 2).intervalIntegrable_of_Icc hL
  have hj : IntervalIntegrable (fun s => (g s)^2) volume 0 L :=
    (hg.pow 2).intervalIntegrable_of_Icc hL
  have hsub : uIcc a b ⊆ uIcc 0 L := by rw [uIcc_of_le hab, uIcc_of_le hL]; exact sub
  simp only [Pi.pow_apply] at ht
  rw [← ht]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable_of_Icc hab)
    ((hi.add hj).mono_set hsub) ?_).trans ?_
  · intro y _
    change |2*f y*g y| ≤ (f y)^2 + (g y)^2
    exact abs_le.mpr ⟨by linarith [sq_nonneg (f y + g y)], by linarith [sq_nonneg (f y - g y)]⟩
  · refine (intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (hi.add hj)).trans_eq ?_
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_of_le hL,
      intervalIntegral.integral_of_le hL, endNorm, endNorm,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem read_sobolev (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L))
    (hg : ContinuousOn g (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (g x) x)
    (he : f 0 = 0 ∨ f L = 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |f x| ≤ endNorm L f + endNorm L g := by
  have hn := endNorm_nonneg L f
  have hp := endNorm_nonneg L g
  apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg hn hp)).mp
  rw [sq_abs]
  have hs : (f x)^2 ≤ (endNorm L f)^2 + (endNorm L g)^2 := by
    rcases he with h | h
    · simpa only [h, zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg (sq_nonneg (f x))]
        using read_diff hL hf hg hd le_rfl hx.1 hx.2
    · simpa only [h, zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg (f x))]
        using read_diff hL hf hg hd hx.1 hx.2 le_rfl
  linarith [mul_nonneg hn hp]

private theorem read_measure (L : ℝ) : endMeasure L ≤ half :=
  Measure.restrict_mono (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1) le_rfl

theorem read_memLp (f : H) {u : ℝ → ℝ}
    (he : ∀ᵐ y ∂endMeasure L, u y = (f y).re) : MemLp u 2 (endMeasure L) := by
  have hm := (Lp.memLp f).mono_measure (read_measure L)
  apply hm.of_le
  · exact (Complex.continuous_re.comp_aestronglyMeasurable hm.1).congr (he.mono fun _ h => h.symm)
  · filter_upwards [he] with y hy
    rw [Real.norm_eq_abs, hy]
    exact Complex.abs_re_le_norm _

theorem read_norm (f : H) {u : ℝ → ℝ}
    (he : ∀ᵐ y ∂endMeasure L, u y = (f y).re) : endNorm L u ≤ ‖f‖ := by
  have hm := read_memLp f he
  rw [endNorm_lp hm, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp f).2.ne
  refine le_trans (eLpNorm_mono_ae ?_) (eLpNorm_mono_measure (⇑f) (read_measure L))
  filter_upwards [he] with y hy
  rw [Real.norm_eq_abs, hy]
  exact Complex.abs_re_le_norm _

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_sobolev
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_memLp
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_norm
