import LengthGrowth.ActualFlow.StripBase

/-! Differentiating a spatial integral on a compact time strip.
Both orientations of the spatial interval are allowed, and no time
derivatives at the ends of the strip are needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 700000

variable {a T t x y : ℝ} {f g : ℝ → ℝ → ℝ}

private theorem arc_extend (ha : a ≤ T)
    (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1)) :
    ∃ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) ∧
      ∀ r ∈ Icc a T, ∀ z ∈ Icc (0:ℝ) 1, F r z = f r z := by
  let F (r z : ℝ) := f (max a (min r T)) (max 0 (min z 1))
  have hp : Continuous (fun p : ℝ × ℝ => (max a (min p.1 T),max 0 (min p.2 1))) := by fun_prop
  have hc : Continuous (Function.uncurry F) := hf.comp_continuous hp (fun _ =>
    ⟨⟨le_max_left _ _,max_le ha (min_le_right _ _)⟩,
     ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩⟩)
  refine ⟨F,hc,?_⟩
  intro r hr z hz
  unfold F
  rw [min_eq_left hr.2,max_eq_right hr.1,min_eq_left hz.2,max_eq_right hz.1]

private theorem arc_subset (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    uIcc x y ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)

theorem arc_param_cont
    (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    ContinuousOn (Function.uncurry (fun t y => ∫ z in x..y, f t z))
      (Icc a T ×ˢ Icc (0:ℝ) 1) := by
  by_cases ha : a ≤ T
  · obtain ⟨F,hF,he⟩ := arc_extend ha hf
    have hc : Continuous (fun p : ℝ × ℝ => ∫ z in x..p.2, F p.1 z) :=
      intervalIntegral.continuous_parametric_primitive_of_continuous hF
    apply hc.continuousOn.congr
    intro p hp
    apply intervalIntegral.integral_congr
    exact fun z hz => (he p.1 hp.1 z (arc_subset hx hp.2 hz)).symm
  · intro p hp
    exact (ha (hp.1.1.trans hp.1.2)).elim

theorem arc_param
    (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn (Function.uncurry g) (Icc a T ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ r ∈ Ioo a T, ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => f u z) (g r z) r)
    (ht : t ∈ Ioo a T) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => ∫ z in x..y, f r z) (∫ z in x..y, g t z) t := by
  have ha := ht.1.le.trans ht.2.le
  obtain ⟨G,hG,he⟩ := arc_extend ha hg
  have hxy := arc_subset hx hy
  have hi (r : ℝ) (hr : r ∈ Icc a T) : IntervalIntegrable (f r) volume x y := by
    have hc : ContinuousOn (f r) (uIcc x y) :=
      hf.comp ((continuous_const (y := r)).prodMk continuous_id).continuousOn
        (fun _ hz => ⟨hr,hxy hz⟩)
    exact hc.intervalIntegrable
  have hp (r : ℝ) (hr : r ∈ Icc a T) :
      (∫ z in x..y, f r z) - (∫ z in x..y, f a z) =
        ∫ u in a..r, ∫ z in x..y, G u z := by
    have hI : IntegrableOn (Function.uncurry G) (uIoc a r ×ˢ uIoc x y) :=
      (hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [← intervalIntegral.integral_sub (hi r hr) (hi a ⟨le_rfl,ha⟩),
      intervalIntegral_intervalIntegral_swap hI]
    apply intervalIntegral.integral_congr
    intro z hz
    have hc : ContinuousOn (fun u => f u z) (Icc a r) :=
      hf.comp (continuous_id.prodMk (continuous_const (y := z))).continuousOn
        (fun _ hu => ⟨Icc_subset_Icc_right hr.2 hu,hxy hz⟩)
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hc _
      ((hG.uncurry_right z).intervalIntegrable a r)
    intro u hu
    have hu' : u ∈ Ioo a T := ⟨hu.1,hu.2.trans_le hr.2⟩
    rw [he u (Ioo_subset_Icc_self hu') z (hxy hz)]
    exact hd u hu' z (hxy hz)
  have hc : Continuous (fun u => ∫ z in x..y, G u z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG x y
  have ht' := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hgt : (∫ z in x..y, g t z) = ∫ z in x..y, G t z :=
    intervalIntegral.integral_congr fun z hz => (he t (Ioo_subset_Icc_self ht) z (hxy hz)).symm
  rw [hgt]
  apply (ht'.add_const (∫ z in x..y, f a z)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact sub_eq_iff_eq_add.mp (hp r (Ioo_subset_Icc_self hr))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_param_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_param
