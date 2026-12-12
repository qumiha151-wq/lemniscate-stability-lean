import LengthGrowth.ActualFlow.ArcSensor

/-! The first variation of the position sensor. The interchange of the
two integrals takes place on a bounded triangle, with only L¹ regularity
required of the perturbation. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

theorem phase_continuous {R : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    ContinuousOn (phase R f) (uIcc 0 R) :=
  intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff' (by finiteness)).mp hf)

theorem phase_bound {R : ℝ} (hR : 1 ≤ R) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) {x : ℝ} (hx : x ∈ Icc 0 R) :
    |phase R f x| ≤ ∫ y in (0:ℝ)..R, |f y| := by
  refine (intervalIntegral.abs_integral_le_integral_abs hx.2).trans ?_
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one.trans hR)).mp hf.abs
  rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le (zero_le_one.trans hR)]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h => ⟨hx.1.trans_lt h.1,h.2⟩)

theorem phase_triangle {R : ℝ} (hr : 0 ≤ R) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    (∫ x in (0:ℝ)..R, g x * phase R f x) =
      ∫ y in (0:ℝ)..R, (∫ x in (0:ℝ)..y, g x) * f y := by
  let μ := volume.restrict (Ioc (0:ℝ) R)
  let F (x y : ℝ) := if x < y then g x * f y else 0
  have iv : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hf
  have iw : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hg
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (iw.mul_prod iv).indicator (show MeasurableSet {z : ℝ × ℝ | z.1 < z.2} from
      measurableSet_lt measurable_fst measurable_snd)
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have eq : Ioi x ∩ Ioc 0 R = Ioc x R := by
        ext y
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
      have fd : F x = (Ioi x).indicator (fun y => g x * f y) := by
        funext y
        simp only [F,indicator,mem_Ioi]
      rw [fd,integral_indicator measurableSet_Ioi,show μ = volume.restrict (Ioc 0 R) from rfl,
        Measure.restrict_restrict measurableSet_Ioi,eq,integral_const_mul,
        phase,intervalIntegral.integral_of_le hx.2]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Iio y ∩ Ioc 0 R = Ioo 0 y := by
        ext x
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hy.2⟩⟩
      have fd : (fun x => F x y) = (Iio y).indicator (fun x => g x * f y) := by
        funext x
        simp only [F,indicator,mem_Iio]
      rw [fd,integral_indicator measurableSet_Iio,show μ = volume.restrict (Ioc 0 R) from rfl,
        Measure.restrict_restrict measurableSet_Iio,eq,integral_mul_const,
        intervalIntegral.integral_of_le hy.1.le,integral_Ioc_eq_integral_Ioo]

theorem variation {R : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ} (hk : Continuous k)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    (∫ x in (0:ℝ)..R, -Real.sin (phase R k x) * phase R f x) =
      ∫ x in (0:ℝ)..R, weight R k x * f x := by
  have hg : Continuous (fun x => -Real.sin (phase R k x)) :=
    (Real.continuous_sin.comp (phase_cont R hk)).neg
  simpa only [weight,intervalIntegral.integral_neg] using
    phase_triangle (zero_le_one.trans hR) hf (hg.intervalIntegrable 0 R)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.phase_continuous
#print axioms LengthGrowth.RotatingFront.Rows.Join.phase_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.variation
