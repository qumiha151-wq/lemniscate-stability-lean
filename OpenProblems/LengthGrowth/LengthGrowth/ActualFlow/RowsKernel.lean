import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

open MeasureTheory MeasurableSpace Filter Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LengthGrowth.RotatingFront.Rows
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Every measurable subset of a product uses only countably many measurable
sets in the second coordinate. -/
private theorem section_sets {s : Set (X × Y)} (hs : MeasurableSet s) :
    ∃ D : Set (Set Y), D.Countable ∧ (∀ d ∈ D, MeasurableSet d) ∧
      ∀ x, MeasurableSet[generateFrom D] (Prod.mk x ⁻¹' s) := by
  rw [← generateFrom_prod] at hs
  induction s, hs using generateFrom_induction with
  | hC s hs _ =>
    obtain ⟨a, _, b, hb, rfl⟩ := hs
    refine ⟨{b}, countable_singleton _, by simpa using hb, fun x => ?_⟩
    by_cases hx : x ∈ a
    · simpa [preimage, hx] using
        (measurableSet_generateFrom (mem_singleton b) : MeasurableSet[generateFrom {b}] b)
    · simp [preimage, hx]
  | empty => exact ⟨∅, countable_empty, by simp, by simp⟩
  | compl t _ ih =>
    obtain ⟨D, hD, hm, ht⟩ := ih
    exact ⟨D, hD, hm, fun x => (ht x).compl⟩
  | iUnion s _ ih =>
    choose D hD hm ht using ih
    refine ⟨⋃ n, D n, countable_iUnion hD, ?_, fun x => ?_⟩
    · intro d hd
      obtain ⟨n, hn⟩ := mem_iUnion.mp hd
      exact hm n d hn
    · rw [preimage_iUnion]
      exact MeasurableSet.iUnion fun n =>
        generateFrom_mono (subset_iUnion D n) _ (ht n x)

/-- A single kernel has all its sections measurable in one countably
generated sub-σ-algebra, even if the original measure has nonseparable L². -/
private theorem section_space {f : X × Y → ℂ} (hf : Measurable f) :
    ∃ m : MeasurableSpace Y, m ≤ mY ∧ @CountablyGenerated Y m ∧
      ∀ x, Measurable[m] (fun y => f (x, y)) := by
  choose D hD hm ht using fun n =>
    section_sets (hf (measurableSet_natGeneratingSequence (α := ℂ) n))
  refine ⟨generateFrom (⋃ n, D n), generateFrom_le ?_,
    @CountablyGenerated.mk Y (generateFrom (⋃ n, D n)) ⟨_, countable_iUnion hD, rfl⟩, fun x => ?_⟩
  · intro d hd
    obtain ⟨n, hn⟩ := mem_iUnion.mp hd
    exact hm n d hn
  · rw [← generateFrom_natGeneratingSequence ℂ]
    apply @measurable_generateFrom Y ℂ (generateFrom (⋃ n, D n))
    rintro _ ⟨n, rfl⟩
    exact generateFrom_mono (subset_iUnion D n) _ (ht n x)

private theorem trim_sfinite [SFinite ν] {m : MeasurableSpace Y} (hm : m ≤ mY) :
    SFinite (ν.trim hm) := by
  have eq : ν.trim hm = @Measure.map Y Y mY m id ν := by
    ext s hs
    have hi : @Measurable Y Y mY m id := fun s h => hm s h
    rw [trim_measurableSet_eq hm hs, Measure.map_apply hi hs]
    rfl
  rw [eq]
  infer_instance

private theorem strong_from_dist {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    {f : X → E} (hd : ∀ v, AEMeasurable (fun x => dist (f x) v) μ) :
    AEStronglyMeasurable f μ := by
  let _ := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [aestronglyMeasurable_iff_nullMeasurable_separable]
  refine ⟨?_, univ, isSeparable_univ_iff.2 inferInstance, Eventually.of_forall (fun _ => mem_univ _)⟩
  change Measurable (α := NullMeasurableSpace X μ) f
  apply measurable_of_isOpen
  intro s hs
  choose! r hpos hsub using Metric.isOpen_iff.mp hs
  obtain ⟨t, hts, htc, hcov⟩ := countable_cover_nhdsWithin
    (f := fun v => Metric.ball v (r v)) (s := s) fun v hv =>
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v (hpos v hv))
  have he : s = ⋃ v ∈ t, Metric.ball v (r v) :=
    hcov.antisymm (iUnion₂_subset fun v hv => hsub v (hts hv))
  change NullMeasurableSet (f ⁻¹' s) μ
  have : Countable t := htc
  rw [he, biUnion_eq_iUnion, preimage_iUnion]
  exact NullMeasurableSet.iUnion fun v =>
    (hd v).nullMeasurable (measurableSet_Iio (a := r v))

private theorem l2_sq (v : Lp ℂ 2 ν) :
    ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

variable [SFinite ν]

private theorem lp_second_countable [CountablyGenerated Y] :
    SecondCountableTopology (Lp ℂ 2 ν) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact Lp.SecondCountableTopology

private theorem row_measurable {f : X × Y → ℂ} (hf : Measurable f)
    {m : MeasurableSpace Y} (hm : m ≤ mY) (hc : @CountablyGenerated Y m)
    {w : X → Lp ℂ 2 ν} (hw : ∀ x, w x ∈ @lpMeas Y ℂ ℂ _ _ _ m mY 2 ν)
    (he : ∀ᵐ x ∂μ, ⇑(w x) =ᵐ[ν] fun y => f (x, y)) :
    AEStronglyMeasurable w μ := by
  let _ : MeasurableSpace Y := mY
  have hν := trim_sfinite (ν := ν) hm
  have hsc := @lp_second_countable Y m (ν.trim hm) hν hc
  have : SecondCountableTopology (@lpMeas Y ℂ ℂ _ _ _ m mY 2 ν) :=
    (lpMeasToLpTrimLie ℂ ℂ 2 ν hm).isometry.isEmbedding.secondCountableTopology
  let u : X → lpMeas ℂ ℂ m 2 ν := fun x => ⟨w x, hw x⟩
  suffices hu : AEStronglyMeasurable u μ from
    continuous_subtype_val.comp_aestronglyMeasurable hu
  apply strong_from_dist
  intro v
  let a : Lp ℂ 2 ν := v.val
  have hsm : StronglyMeasurable (fun p : X × Y => ‖f p - a p.2‖ ^ 2) :=
    (hf.stronglyMeasurable.sub ((Lp.stronglyMeasurable a).comp_measurable measurable_snd)).norm.pow 2
  have hm' := (hsm.integral_prod_right' (ν := ν)).measurable.aemeasurable (μ := μ)
  apply hm'.sqrt.congr
  filter_upwards [he] with x hx
  change Real.sqrt (∫ y, ‖f (x, y) - a y‖ ^ 2 ∂ν) = dist (w x) a
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (w x - a)), l2_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (w x) a, hx] with y hsub hy
  simp only [hsub, Pi.sub_apply, hy]

/-- Fubini in L², with one exceptional set of first coordinates. -/
theorem l2_rows {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    ∃ w : X → Lp ℂ 2 ν, MemLp w 2 μ ∧
      ∀ᵐ x ∂μ, ⇑(w x) =ᵐ[ν] fun y => k (x, y) := by
  classical
  let f := hk.1.mk k
  have hf : Measurable f := hk.1.stronglyMeasurable_mk.measurable
  have he : k =ᵐ[μ.prod ν] f := hk.1.ae_eq_mk
  have hl : MemLp f 2 (μ.prod ν) := hk.ae_eq he
  have hi := (memLp_two_iff_integrable_sq_norm hl.1).mp hl
  obtain ⟨m, hm, hc, hs⟩ := section_space hf
  let _ : MeasurableSpace Y := mY
  let g : X → Y → ℂ := fun x y => f (x, y)
  let w : X → Lp ℂ 2 ν := fun x =>
    if h : MemLp (g x) 2 ν then h.toLp _ else 0
  have hw : ∀ x, w x ∈ lpMeas ℂ ℂ m 2 ν := by
    intro x
    dsimp only [w]
    split
    · rename_i h
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((hs x).stronglyMeasurable.aestronglyMeasurable.congr h.coeFn_toLp.symm)
    · exact Submodule.zero_mem _
  have hwf : ∀ᵐ x ∂μ, ⇑(w x) =ᵐ[ν] g x := by
    filter_upwards [(integrable_prod_iff hi.1).mp hi |>.1] with x hx
    have h : MemLp (g x) 2 ν :=
      (memLp_two_iff_integrable_sq_norm
        ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr hx
    simp only [w, dif_pos h]
    exact h.coeFn_toLp
  refine ⟨w, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm (row_measurable hf hm hc hw hwf)]
    apply hi.integral_prod_left.congr
    filter_upwards [hwf] with x hx
    rw [l2_sq]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [hy]
  · filter_upwards [hwf, Measure.ae_ae_of_ae_prod he] with x hx hx'
    exact hx.trans (EventuallyEq.symm hx')

/-- An L² kernel defines an L² family of bounded linear functionals.
The exceptional set is independent of the vector tested against the kernel. -/
theorem kernel_rows {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    ∃ R : X → (Lp ℂ 2 ν →L[ℂ] ℂ), MemLp R 2 μ ∧
      ∀ᵐ x ∂μ, ∀ v : Lp ℂ 2 ν, R x v = ∫ y, k (x, y) * v y ∂ν := by
  obtain ⟨w, hw, he⟩ := l2_rows hk.star
  refine ⟨innerSL ℂ ∘ w, (innerSL ℂ).comp_memLp' hw, ?_⟩
  filter_upwards [he] with x hx
  intro v
  rw [Function.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [RCLike.inner_apply, hy]
  change v y * conj (conj (k (x, y))) = _
  rw [starRingEnd_self_apply, mul_comm]

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.kernel_rows

