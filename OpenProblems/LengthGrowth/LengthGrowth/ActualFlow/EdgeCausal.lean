import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Backward vanishing from an integrated evolution and a sign condition.
The finite interval energy identity follows by swapping integration on
a triangle. No differentiability of the forcing is needed. -/

noncomputable section
open MeasureTheory Filter Set

namespace LengthGrowth.RotatingFront.Rows.Edge

set_option maxHeartbeats 800000

private def pairing (x y : H) : ℝ := (inner ℂ x y).re

private theorem pairing_comm (x y : H) : pairing x y = pairing y x :=
  inner_re_symm (𝕜 := ℂ) _ _

private theorem pairing_sub (x y z : H) : pairing x (y - z) = pairing x y - pairing x z := by
  rw [pairing, inner_sub_right, Complex.sub_re]
  rfl

private theorem pairing_self (x : H) : pairing x x = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem pairing_norm (x y : H) : ‖pairing x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)

private theorem pairing_int {v : ℝ → H} {μ : Measure ℝ} (hv : Integrable v μ) (c : H) :
    (∫ x, pairing c (v x) ∂μ) = pairing c (∫ x, v x ∂μ) := by
  unfold pairing
  exact (integral_re (hv.const_inner (𝕜 := ℂ) c)).trans
    (congrArg Complex.re (integral_inner (𝕜 := ℂ) hv c))

private theorem triangle {v : ℝ → H} (hv : MemLp v 2 volume) (s t : ℝ) :
    (∫ x in Ioc s t, pairing (v x) (∫ y in Ioc s x, v y)) =
      ∫ y in Ioc s t, pairing (v y) (∫ x in Ioc y t, v x) := by
  let μ := volume.restrict (Ioc s t)
  let F (x y : ℝ) := if y < x then pairing (v x) (v y) else 0
  have hi (a b : ℝ) : IntegrableOn v (Ioc a b) :=
    ((hv.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hm : Integrable v μ := hi s t
  have hprod : Integrable (fun z : ℝ × ℝ => pairing (v z.1) (v z.2)) (μ.prod μ) := by
    apply (hm.norm.mul_prod hm.norm).mono'
    · exact Complex.continuous_re.comp_aestronglyMeasurable
        (hm.1.comp_fst.inner (𝕜 := ℂ) hm.1.comp_snd)
    · exact Eventually.of_forall fun _ => pairing_norm _ _
  have hf : Integrable (Function.uncurry F) (μ.prod μ) :=
    hprod.indicator (show MeasurableSet {z : ℝ × ℝ | z.2 < z.1} from
      measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have eq : Iio x ∩ Ioc s t = Ioo s x := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩
      have fd : F x = (Iio x).indicator (fun y => pairing (v x) (v y)) := by
        funext y
        simp only [F, indicator, mem_Iio]
      rw [fd, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Iio, eq, ← integral_Ioc_eq_integral_Ioo,
        pairing_int (hi s x)]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Ioi y ∩ Ioc s t = Ioc y t := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
      have fd : (fun x => F x y) = (Ioi y).indicator (fun x => pairing (v y) (v x)) := by
        funext x
        simp only [F, indicator, mem_Ioi, pairing_comm (v x) (v y)]
      rw [fd, integral_indicator measurableSet_Ioi, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, eq, pairing_int (hi y t)]

/-- The integrated product rule for the squared norm on a finite interval. -/
theorem energy_interval {U v : ℝ → H} (hc : Continuous U)
    (hu : MemLp U 2 volume) (hv : MemLp v 2 volume)
    (hi : ∀ s t, U t - U s = ∫ r in s..t, v r) {s t : ℝ} (hst : s ≤ t) :
    ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in Ioc s t, (inner ℂ (U r) (v r)).re := by
  have prim {a b : ℝ} (hab : a ≤ b) : (∫ r in Ioc a b, v r) = U b - U a := by
    rw [hi, intervalIntegral.integral_of_le hab]
  have hv' : Integrable v (volume.restrict (Ioc s t)) :=
    ((hv.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h0 : Integrable (fun r => pairing (U r) (v r)) volume := by
    apply (hu.norm.integrable_mul hv.norm).mono'
    exact Complex.continuous_re.comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.inner (𝕜 := ℂ) hv.1)
    exact Eventually.of_forall fun _ => pairing_norm _ _
  have hx (z : H) : Integrable (fun r => pairing z (v r)) (volume.restrict (Ioc s t)) :=
    (hv'.const_inner (𝕜 := ℂ) z).re
  have left : (∫ x in Ioc s t, pairing (v x) (∫ y in Ioc s x, v y)) =
      (∫ x in Ioc s t, pairing (U x) (v x)) - pairing (U s) (U t - U s) := by
    rw [← prim hst, ← pairing_int hv', ← integral_sub h0.integrableOn (hx _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [prim hx.1.le, pairing_sub, pairing_comm (v x) (U x), pairing_comm (v x) (U s)]
  have right : (∫ y in Ioc s t, pairing (v y) (∫ x in Ioc y t, v x)) =
      pairing (U t) (U t - U s) - ∫ x in Ioc s t, pairing (U x) (v x) := by
    rw [← prim hst, ← pairing_int hv', ← integral_sub (hx _) h0.integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [prim hy.2, pairing_sub, pairing_comm (v y) (U t), pairing_comm (v y) (U y)]
  have h := left.symm.trans ((triangle hv s t).trans right)
  rw [pairing_sub, pairing_sub, pairing_self, pairing_self, pairing_comm (U t) (U s)] at h
  change ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in Ioc s t, pairing (U r) (v r)
  linarith only [h]

/-- A trajectory dissipating energy for nonpositive times and square
integrable on the full line is identically zero up to and including zero. -/
theorem causal {U v : ℝ → H} (hc : Continuous U) (hu : MemLp U 2 volume)
    (hv : MemLp v 2 volume) (hi : ∀ s t, U t - U s = ∫ r in s..t, v r)
    (he : ∀ᵐ t ∂volume, t ≤ 0 → (inner ℂ (U t) (v t)).re ≤ 0)
    (t : ℝ) (ht : t ≤ 0) : U t = 0 := by
  have antitone (s : ℝ) (hs : s ≤ t) : ‖U t‖ ^ 2 ≤ ‖U s‖ ^ 2 := by
    rw [← sub_nonpos, energy_interval hc hu hv hi hs]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioc] with r hr hm
    exact hr (hm.2.trans ht)
  by_contra hn
  have hp : 0 < ‖U t‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  have hfin := ((memLp_two_iff_integrable_sq_norm hu.1).mp hu).measure_norm_ge_lt_top hp
  have hsub : Iic t ⊆ {s | ‖U t‖ ^ 2 ≤ ‖‖U s‖ ^ 2‖} := by
    intro s hs
    exact (antitone s hs).trans (le_abs_self _)
  exact (lt_of_le_of_lt (measure_mono hsub) hfin).ne Real.volume_Iic

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.energy_interval
#print axioms LengthGrowth.RotatingFront.Rows.Edge.causal

