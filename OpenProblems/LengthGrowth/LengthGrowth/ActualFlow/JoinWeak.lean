import LengthGrowth.ActualFlow.EdgeFull

/-! The time distributional equation against a moving spatial test in H.
The primitive argument uses Fubini only over a bounded time square. -/

noncomputable section
open MeasureTheory Filter Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem integrable_inner_test {u ψ : ℝ → H} (hu : MemLp u 2 volume)
    (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun t => inner ℂ (ψ t) (u t)) volume := by
  apply (integrable_test hu.norm hψ.norm hs.norm).mono'
  · exact hψ.aestronglyMeasurable.inner hu.1
  exact Eventually.of_forall fun _ => norm_inner_le_norm _ _

private theorem left_int {μ : Measure ℝ} {ψ : ℝ → H} (hψ : Integrable ψ μ) (z : H) :
    (∫ x, inner ℂ (ψ x) z ∂μ) = inner ℂ (∫ x, ψ x ∂μ) z := by
  rw [← inner_conj_symm, ← integral_inner hψ, ← integral_conj]
  simp_rw [inner_conj_symm]

private theorem triangle {w v : ℝ → H} (hw : Continuous w) (hv : MemLp v 2 volume) (s t : ℝ) :
    (∫ x in Ioc s t, inner ℂ (w x) (∫ y in Ioc s x, v y)) =
      ∫ y in Ioc s t, inner ℂ (∫ x in Ioc y t, w x) (v y) := by
  let μ := volume.restrict (Ioc s t)
  let F (x y : ℝ) := if y < x then inner ℂ (w x) (v y) else 0
  have hi (a b : ℝ) : IntegrableOn v (Ioc a b) :=
    ((hv.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hm : Integrable v μ := hi s t
  have hn : Integrable w μ := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hprod : Integrable (fun z : ℝ × ℝ => inner ℂ (w z.1) (v z.2)) (μ.prod μ) := by
    apply (hn.norm.mul_prod hm.norm).mono'
    · exact hn.1.comp_fst.inner hm.1.comp_snd
    exact Eventually.of_forall fun _ => norm_inner_le_norm _ _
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
      have fd : F x = (Iio x).indicator (fun y => inner ℂ (w x) (v y)) := by
        funext y
        simp only [F, indicator, mem_Iio]
      rw [fd, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Iio, eq, ← integral_Ioc_eq_integral_Ioo,
        integral_inner (hi s x)]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Ioi y ∩ Ioc s t = Ioc y t := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
      have fd : (fun x => F x y) = (Ioi y).indicator (fun x => inner ℂ (w x) (v y)) := by
        funext x
        simp only [F, indicator, mem_Ioi]
      have i : IntegrableOn w (Ioc y t) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [fd, integral_indicator measurableSet_Ioi, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, eq, left_int i]

/-- Scalar integration by parts for an arbitrary compactly supported
C¹ time path in the spatial Hilbert space. -/
theorem weak_inner {u v ψ : ℝ → H} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : Edge.Weak u v) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ t, inner ℂ (deriv ψ t) (u t)) = -(∫ t, inner ℂ (ψ t) (v t)) := by
  obtain ⟨U,_,he,hU⟩ := Edge.weak_primitive hu hv hw
  obtain ⟨lo,hlo⟩ := hs.isCompact.bddBelow
  obtain ⟨hi,hhi⟩ := hs.isCompact.bddAbove
  let a := lo - 1
  let b := max a (hi + 1)
  have hab : a ≤ b := le_max_left _ _
  have sub : tsupport ψ ⊆ Ioo a b := fun _ hx =>
    ⟨lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (hlo hx),
      lt_of_lt_of_le (lt_of_le_of_lt (hhi hx) (lt_add_one _)) (le_max_right _ _)⟩
  have ha : ψ a = 0 := by
    by_contra h
    exact lt_irrefl _ (sub (subset_tsupport ψ h)).1
  have hb : ψ b = 0 := by
    by_contra h
    exact lt_irrefl _ (sub (subset_tsupport ψ h)).2
  have hsd : Function.support (deriv ψ) ⊆ Ioc a b :=
    support_deriv_subset.trans (sub.trans Ioo_subset_Ioc_self)
  have hsψ : Function.support ψ ⊆ Ioc a b :=
    (subset_tsupport ψ).trans (sub.trans Ioo_subset_Ioc_self)
  have hd := hψ.continuous_deriv le_rfl
  have hdint : IntegrableOn (deriv ψ) (Ioc a b) :=
    hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have prim (s : ℝ) (hsb : s ≤ b) : (∫ x in Ioc s b, deriv ψ x) = -ψ s := by
    rw [← intervalIntegral.integral_of_le hsb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hψ.differentiable one_ne_zero x).hasDerivAt) (hd.intervalIntegrable _ _),
      hb,zero_sub]
  have left : (∫ x in Ioc a b, inner ℂ (deriv ψ x) (∫ y in Ioc a x, v y)) =
      ∫ x, inner ℂ (deriv ψ x) (u x) := by
    calc
      _ = ∫ x in Ioc a b, inner ℂ (deriv ψ x) (u x) - inner ℂ (deriv ψ x) (U a) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he] with x hx hu'
        rw [← intervalIntegral.integral_of_le hx.1.le, ← hU, hu', inner_sub_right]
      _ = _ := by
        rw [integral_sub (integrable_inner_test hu hd hs.deriv).integrableOn
            (hdint.inner_const (𝕜 := ℂ) _),
          left_int hdint, prim a hab, ha, neg_zero, inner_zero_left, sub_zero]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have h : deriv ψ x = 0 := by
            by_contra hn
            exact hx (hsd hn)
          rw [h,inner_zero_left]
  have right : (∫ y in Ioc a b, inner ℂ (∫ x in Ioc y b, deriv ψ x) (v y)) =
      -(∫ y, inner ℂ (ψ y) (v y)) := by
    calc
      _ = ∫ y in Ioc a b, -inner ℂ (ψ y) (v y) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [prim y hy.2,inner_neg_left]
      _ = _ := by
        rw [integral_neg]
        congr 1
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          have h : ψ y = 0 := by
            by_contra hn
            exact hy (hsψ hn)
          rw [h,inner_zero_left]
  exact left.symm.trans ((triangle hd hv a b).trans right)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.weak_inner
