import LengthGrowth.ActualFlow.StripBase

/-! A spatial derivative passes through a time integral on the closed
unit interval. The proof recovers a primitive on the full interval
before taking the derivative, retaining both one-sided traces. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

variable {a T z : ℝ} {f g : ℝ → ℝ → ℝ}

private theorem arc_time_primitive
    (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn (Function.uncurry g) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hd : StripLink a T f g) (ha : a ≤ T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in a..T, f t x) - (∫ t in a..T, f t 0) =
      ∫ r in (0:ℝ)..x, ∫ t in a..T, g t r := by
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : IntervalIntegrable (fun t => f t r) volume a T :=
    (hf.comp (continuous_id.prodMk (continuous_const (y := r))).continuousOn
      (fun _ ht => ⟨ht,hr⟩)).intervalIntegrable_of_Icc ha
  have hm : IntegrableOn (Function.uncurry g) (uIoc a T ×ˢ uIoc 0 x) := by
    rw [uIoc_of_le ha,uIoc_of_le hx.1]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))
  rw [← intervalIntegral.integral_sub (hi x hx) (hi 0 ⟨le_rfl,zero_le_one⟩),
    ← intervalIntegral_intervalIntegral_swap hm]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  have cf : ContinuousOn (f t) (Icc 0 x) :=
    hf.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      (fun _ hr => ⟨ht,Icc_subset_Icc_right hx.2 hr⟩)
  have cg : ContinuousOn (g t) (Icc 0 x) :=
    hg.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      (fun _ hr => ⟨ht,Icc_subset_Icc_right hx.2 hr⟩)
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cf _
    (cg.intervalIntegrable_of_Icc hx.1)
  intro r hr
  have h₁ := hr.2.trans_le hx.2
  exact (hd t ht r ⟨hr.1.le,h₁.le⟩).hasDerivAt (Icc_mem_nhds hr.1 h₁)

theorem arc_swap
    (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn (Function.uncurry g) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hd : StripLink a T f g) (ha : a ≤ T) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun x => ∫ t in a..T, f t x) (∫ t in a..T, g t z) (Icc 0 1) z := by
  let G (r t : ℝ) := g (max a (min t T)) (max 0 (min r 1))
  have hp : Continuous (fun p : ℝ × ℝ => (max a (min p.2 T),max 0 (min p.1 1))) := by fun_prop
  have hc : Continuous (Function.uncurry G) := hg.comp_continuous hp (fun _ =>
    ⟨⟨le_max_left _ _,max_le ha (min_le_right _ _)⟩,
     ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩⟩)
  let P (r : ℝ) := ∫ t in a..T, G r t
  have cp : Continuous P :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a T
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : P r = ∫ t in a..T, g t r := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha] at ht
    change g (max a (min t T)) (max 0 (min r 1)) = g t r
    rw [min_eq_left ht.2,max_eq_right ht.1,min_eq_left hr.2,max_eq_right hr.1]
  have hdP := intervalIntegral.integral_hasDerivAt_right (cp.intervalIntegrable 0 z)
    (cp.stronglyMeasurableAtFilter _ _) cp.continuousAt
  rw [← he z hz]
  apply (hdP.add_const (∫ t in a..T, f t 0)).hasDerivWithinAt.congr_of_mem _ hz
  intro x hx
  apply sub_eq_iff_eq_add.mp
  rw [arc_time_primitive hf hg hd ha hx]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hx.1] at hr
  exact (he r (Icc_subset_Icc_right hx.2 hr)).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_swap
