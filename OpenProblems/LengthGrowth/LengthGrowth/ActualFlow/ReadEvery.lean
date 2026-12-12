import LengthGrowth.ActualFlow.ReadPrimitive

/-! A time-continuous L² field agrees with its continuous space-time
representative on every moving slice, including the initial slice. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

variable {L : ℝ → ℝ} {U : ℝ → H} {f : ℝ → ℝ → ℝ}

theorem read_integral_every (hL : Continuous L) (hl : ∀ t, 1 ≤ L t) (hU : Continuous U)
    (hf : Continuous (Function.uncurry f))
    (he : ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (L t), f t x = (U t x).re)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Icc 0 (L t)) :
    (∫ x in (0:ℝ)..r, f t x) = readPrimitive (U t) r := by
  let m (s : ℝ) := min r (L s)
  have hm : Continuous m := continuous_const.min hL
  have hp (s : ℝ) : 0 ≤ m s := le_min hr.1 (zero_le_one.trans (hl s))
  let F (s : ℝ) := ∫ x in (0:ℝ)..m s, f s x
  let G (s : ℝ) := readPrimitive (U s) (m s)
  have hF : Continuous F := (moving_integral hf).comp (continuous_id'.prodMk hm)
  have hG : Continuous G := read_cont.comp (hU.prodMk hm)
  have hag : F =ᵐ[volume.restrict (Ici (0:ℝ))] G := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [he] with s hs
    unfold F G readPrimitive
    rw [max_eq_left (hp s)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (hp s)]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (min_le_right _ _)) le_rfl) hs
  have hu : Ici (0:ℝ) ⊆ closure (_root_.interior (Ici (0:ℝ))) := by rw [interior_Ici, closure_Ioi]
  have hh : F t = G t :=
    Measure.eqOn_of_ae_eq (μ := volume) hag hF.continuousOn hG.continuousOn hu ht
  simpa only [F, G, m, min_eq_left hr.2] using hh

private theorem recover_slice {a : ℝ} (ha : 0 ≤ a) {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 a) (hq : IntervalIntegrable q volume 0 a)
    (he : ∀ r ∈ Icc 0 a, (∫ y in (0:ℝ)..r, p y) = ∫ y in (0:ℝ)..r, q y) :
    ∀ᵐ x ∂endMeasure a, p x = q x := by
  unfold endMeasure
  rw [← restrict_Ioo_eq_restrict_Ioc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hp.ae_hasDerivAt_integral, hq.ae_hasDerivAt_integral] with x hx hy h
  have hx' : x ∈ uIcc 0 a := by
    rw [uIcc_of_le ha]
    exact Ioo_subset_Icc_self h
  apply (hx hx' 0 left_mem_uIcc).unique
  apply (hy hx' 0 left_mem_uIcc).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with y h' using he y (Ioo_subset_Icc_self h')

theorem read_every (hL : Continuous L) (hl : ∀ t, 1 ≤ L t) (hU : Continuous U)
    (hf : Continuous (Function.uncurry f))
    (he : ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (L t), f t x = (U t x).re)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂endMeasure (L t), f t x = (U t x).re := by
  have htL := zero_le_one.trans (hl t)
  have cf : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id')
  have hi := (interval_L2 (Lp.memLp (U t)) le_rfl htL).1
  have hi' : IntervalIntegrable (fun x => (U t x).re) volume 0 (L t) :=
    intervalIntegrable_iff.mpr (intervalIntegrable_iff.mp hi).re
  refine recover_slice htL (cf.intervalIntegrable 0 _) hi' ?_
  intro r hr
  rw [read_integral_every hL hl hU hf he ht hr, readPrimitive, max_eq_left hr.1]

#print axioms read_integral_every
#print axioms read_every

end LengthGrowth.RotatingFront.Rows.Join
