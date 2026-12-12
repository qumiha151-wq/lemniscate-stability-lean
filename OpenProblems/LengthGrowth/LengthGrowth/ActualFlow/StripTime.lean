import LengthGrowth.ActualFlow.ModeOde
import LengthGrowth.ActualFlow.ModeUnique

/-! A continuous representative of the weak time derivative on a
positive compact strip determines the ordinary derivative there.
Spatial endpoints are recovered by uniqueness for the mixed sine basis. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

variable {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    {s T : ℝ} {V : ℝ → ℝ → ℝ}

theorem UnitFlow.mode_change (h : UnitFlow R ω l W Q) (hs : 0 < s) (hT : s ≤ T)
    (ξ : ℝ) :
    modePair (W T 0 - W s 0) (modeSin ξ) = ∫ t in s..T, modePair (Q t) (modeSin ξ) := by
  have hi (S : ℝ) (hS : 0 < S) :
      IntegrableOn (fun t => modePair (Q t) (modeSin ξ)) (Ioc 0 S) := by
    have hm := modePair_meas h.weak.time (modeSin_cont ξ)
    have hh : MemLp (fun t => modePair (Q t) (modeSin ξ)) 2 (endMeasure S) :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
        (h.mode_square hS (modeSin_cont ξ) (modeSin_bound ξ))
    exact hh.integrable (by norm_num)
  have hv : Continuous (modeValue W ξ) :=
    modePair_cont (f := fun t => W t 0) h.weak.c₀ (modeSin_cont ξ)
  have hd := mode_primitive hv hi
    (fun _ hp hk he => h.mode_limit hp hk he (by unfold modeSin; fun_prop) (modeSin_bound ξ))
    s T hs hT
  calc
    _ = modeValue W ξ T - modeValue W ξ s := by
      unfold modeValue modePair
      simp only [Pi.sub_apply,sub_mul]
      have hm := read_mem (modeSin_cont ξ) 1
      exact integral_sub ((h.value_mem T).integrable_mul hm) ((h.value_mem s).integrable_mul hm)
    _ = _ := by
      rw [← hd.1.integral_deriv_eq_sub,intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_of_le hT]
      apply integral_congr_ae
      filter_upwards [hd.2] with t ht using ht.deriv

private theorem strip_swap (hT : s ≤ T) (hv : Continuous (Function.uncurry V))
    (ξ : ℝ) :
    (∫ t in s..T, modePair (V t) (modeSin ξ)) =
      modePair (fun z => ∫ r in s..T, V r z) (modeSin ξ) := by
  let F (t z : ℝ) := V t z * modeSin ξ z
  have hc : Continuous (Function.uncurry F) := hv.mul ((modeSin_cont ξ).comp continuous_snd)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc s T)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold modePair
  rw [intervalIntegral.integral_of_le hT,integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (∫ r in Ioc s T, V r z * modeSin ξ z) = (∫ r in s..T, V r z) * modeSin ξ z
  rw [intervalIntegral.integral_of_le hT,integral_mul_const]

private theorem UnitFlow.strip_primitive (h : UnitFlow R ω l W Q)
    (hs : 0 < s) (hT : s ≤ T)
    (hv : ContinuousOn (Function.uncurry V) (Icc s T ×ˢ Icc (0:ℝ) 1))
    (he : ∀ᵐ t ∂volume.restrict (Ioc s T), Q t =ᵐ[endMeasure 1] V t) :
    ∃ U : ℝ → ℝ → ℝ, Continuous (Function.uncurry U) ∧
      (∀ t ∈ Icc s T, ∀ z ∈ Icc (0:ℝ) 1, U t z = V t z) ∧
      ∀ t ∈ Icc s T, ∀ z ∈ Icc (0:ℝ) 1, W t 0 z - W s 0 z = ∫ r in s..t, U r z := by
  let U (t z : ℝ) := V (max s (min t T)) (max 0 (min z 1))
  have hπ : Continuous (fun p : ℝ × ℝ => (max s (min p.1 T),max 0 (min p.2 1))) := by fun_prop
  have hc : Continuous (Function.uncurry U) := hv.comp_continuous hπ (fun _ =>
      ⟨⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩,
       ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩⟩)
  have hu (t : ℝ) (ht : t ∈ Icc s T) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : U t z = V t z := by
    unfold U
    rw [min_eq_left ht.2,max_eq_right ht.1,min_eq_left hz.2,max_eq_right hz.1]
  refine ⟨U,hc,hu,?_⟩
  intro t ht
  have hc' : Continuous (Function.uncurry (fun z r => U r z)) := hc.comp continuous_swap
  have hp : Continuous (fun z => ∫ r in s..t, U r z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc' s t
  change EqOn (W t 0 - W s 0) (fun z => ∫ r in s..t, U r z) (Icc 0 1)
  apply mode_unique ((h.weak.c₀.uncurry_left t).sub (h.weak.c₀.uncurry_left s)) hp
  intro i
  rw [h.mode_change hs ht.1,← strip_swap ht.1 hc,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have hm : volume.restrict (Ioc s t) ≤ volume.restrict (Ioc s T) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  filter_upwards [ae_mono hm he,ae_restrict_mem measurableSet_Ioc] with r hr hr'
  apply integral_congr_ae
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with z hz hz'
  rw [hz,hu r ⟨hr'.1.le,hr'.2.trans ht.2⟩ z (Ioc_subset_Icc_self hz')]

theorem UnitFlow.strip_integral (h : UnitFlow R ω l W Q)
    (hs : 0 < s) (hT : s ≤ T)
    (hv : ContinuousOn (Function.uncurry V) (Icc s T ×ˢ Icc (0:ℝ) 1))
    (he : ∀ᵐ t ∂volume.restrict (Ioc s T), Q t =ᵐ[endMeasure 1] V t)
    {t : ℝ} (ht : t ∈ Icc s T) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    W t 0 z - W s 0 z = ∫ r in s..t, V r z := by
  obtain ⟨U,_,hu,hp⟩ := h.strip_primitive hs hT hv he
  rw [hp t ht z hz]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact hu r ⟨hr.1,hr.2.trans ht.2⟩ z hz

theorem UnitFlow.strip_time (h : UnitFlow R ω l W Q)
    (hs : 0 < s) (hT : s ≤ T)
    (hv : ContinuousOn (Function.uncurry V) (Icc s T ×ˢ Icc (0:ℝ) 1))
    (he : ∀ᵐ t ∂volume.restrict (Ioc s T), Q t =ᵐ[endMeasure 1] V t)
    {t : ℝ} (ht : t ∈ Ioo s T) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => W r 0 z) (V t z) t := by
  obtain ⟨U,hc,hu,hp⟩ := h.strip_primitive hs hT hv he
  have c := hc.uncurry_right z
  rw [← hu t (Ioo_subset_Icc_self ht) z hz]
  have hd := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable s t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  apply (hd.add_const (W s 0 z)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact sub_eq_iff_eq_add.mp (hp r (Ioo_subset_Icc_self hr) z hz)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_change
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.strip_integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.strip_time
