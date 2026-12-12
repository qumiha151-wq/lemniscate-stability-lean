import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic

/-! A uniform trace estimate and a one-half Hölder bound for complex
functions on the closed half-line, assuming the integral form of the FTC. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows

variable {f g : ℝ → ℂ}

/-- Cauchy-Schwarz against the indicator of the interval on the half-line. -/
theorem interval_L2 (hg : MemLp g 2 (volume.restrict (Ioi (0:ℝ))))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable g volume s t ∧
      ‖∫ r in s..t, g r‖ ≤ Real.sqrt (t-s) * ‖hg.toLp g‖ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have sub : Ioc s t ⊆ Ioi (0:ℝ) := fun _ h => lt_of_le_of_lt hs h.1
  have res : μ.restrict (Ioc s t) = volume.restrict (Ioc s t) :=
    Measure.restrict_restrict_of_subset sub
  have meas : μ (Ioc s t) = ENNReal.ofReal (t-s) := by
    rw [show μ = volume.restrict (Ioi (0:ℝ)) from rfl,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left sub, Real.volume_Ioc]
  have fin : μ (Ioc s t) ≠ ⊤ := by rw [meas]; exact ENNReal.ofReal_ne_top
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst, intervalIntegral.integral_of_le hst]
  unfold IntegrableOn
  rw [← res]
  constructor
  · have hi := integrableOn_Lp_of_measure_ne_top (hg.toLp g) (by norm_num) fin
    exact Integrable.congr hi (ae_restrict_of_ae hg.coeFn_toLp)
  · rw [integral_congr_ae (ae_restrict_of_ae hg.coeFn_toLp.symm),
      ← L2.inner_indicatorConstLp_one measurableSet_Ioc fin]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      measureReal_def, meas, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), Real.sqrt_eq_rpow]
    norm_num

theorem holder (hg : MemLp g 2 (volume.restrict (Ioi (0:ℝ))))
    (ftc : ∀ s t, 0 ≤ s → s ≤ t → f t - f s = ∫ r in s..t, g r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖f t - f s‖ ≤ Real.sqrt |t-s| * ‖hg.toLp g‖ := by
  rcases le_total s t with h | h
  · rw [ftc s t hs h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (interval_L2 hg hs h).2
  · rw [norm_sub_rev, ftc t s ht h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (interval_L2 hg ht h).2

/-- Compare the trace with the average on the next unit interval. -/
theorem trace_bound (hf : MemLp f 2 (volume.restrict (Ioi (0:ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0:ℝ))))
    (ftc : ∀ s t, 0 ≤ s → s ≤ t → f t - f s = ∫ r in s..t, g r)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖f s‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
  have hstep : s ≤ s + 1 := by linarith
  obtain ⟨hfint, hfmean⟩ := interval_L2 hf hs hstep
  have hdiff : ‖∫ r in s..s+1, f s - f r‖ ≤ ‖hg.toLp g‖ * |s + 1 - s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hstep]
    intro r hr
    rw [norm_sub_rev]
    apply (holder hg ftc hs (hs.trans hr.1.le)).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
    exact Real.sqrt_le_one.mpr (by linarith [hr.2])
  rw [intervalIntegral.integral_sub intervalIntegrable_const hfint,
    intervalIntegral.integral_const, add_sub_cancel_left, one_smul, abs_one, mul_one] at hdiff
  rw [add_sub_cancel_left, Real.sqrt_one, one_mul] at hfmean
  exact (norm_le_norm_sub_add (f s) (∫ r in s..s+1, f r)).trans
    ((add_le_add hdiff hfmean).trans_eq (add_comm _ _))

#print axioms interval_L2
#print axioms holder
#print axioms trace_bound

end LengthGrowth.RotatingFront.Rows
