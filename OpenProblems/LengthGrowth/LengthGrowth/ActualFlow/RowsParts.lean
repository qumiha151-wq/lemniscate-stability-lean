import LengthGrowth.ActualFlow.RowsEmbedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Half-line integration by parts for adjacent entries of the graph domain.
The finite interval argument uses Fubini over a triangle. At infinity the
boundary product is integrable and has a limit, which must be zero. -/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ComplexConjugate
namespace LengthGrowth.RotatingFront.Rows

private theorem triangle {R : ℝ} {a b : ℝ → ℂ}
    (ha : Integrable a (volume.restrict (Ioc 0 R)))
    (hb : Integrable b (volume.restrict (Ioc 0 R))) :
    (∫ x in Ioc 0 R, a x * (∫ y in Ioc 0 x, b y)) =
      ∫ y in Ioc 0 R, (∫ x in Ioc y R, a x) * b y := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  let F (x y : ℝ) := if y < x then a x * b y else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have h := (ha.mul_prod hb).indicator
      (show MeasurableSet {z : ℝ × ℝ | z.2 < z.1} from
        measurableSet_lt measurable_snd measurable_fst)
    exact h
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have eq : Iio x ∩ Ioc (0:ℝ) R = Ioo 0 x := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩
      have fd : F x = (Iio x).indicator (fun y => a x * b y) := by
        funext y
        simp only [F, indicator, mem_Iio]
      rw [fd, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc 0 R) from rfl,
        Measure.restrict_restrict measurableSet_Iio, eq, integral_const_mul, integral_Ioc_eq_integral_Ioo]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Ioi y ∩ Ioc (0:ℝ) R = Ioc y R := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
      have fd : (fun x => F x y) = (Ioi y).indicator (fun x => a x * b y) := by
        funext x
        simp only [F, indicator, mem_Ioi]
      rw [fd, integral_indicator measurableSet_Ioi, show μ = volume.restrict (Ioc 0 R) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, eq, integral_mul_const]

private theorem limit_zero {f : ℝ → ℂ} {z : ℂ}
    (hi : Integrable f half) (hl : Tendsto f atTop (𝓝 z)) : z = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hfin := hi.measure_norm_ge_lt_top (show 0 < ‖z‖ / 2 by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (hl.norm.eventually (lt_mem_nhds (show ‖z‖ / 2 < ‖z‖ by linarith)))
  have sub : Ioi (max R 0) ⊆ {x | ‖z‖ / 2 ≤ ‖f x‖} :=
    fun x hx => le_of_lt (hR x ((le_max_left R 0).trans (le_of_lt hx)))
  have hf := lt_of_le_of_lt (measure_mono sub) hfin
  have he : half (Ioi (max R 0)) = ⊤ := by
    unfold half
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
      (Ioi_subset_Ioi (le_max_right _ _)), Real.volume_Ioi]
  exact hf.ne he


private def prod (f g : H) (x : ℝ) : ℂ := conj (f x) * g x

private theorem prod_int (f g : H) : Integrable (prod f g) half := by
  simpa only [RCLike.inner_apply'] using! (L2.integrable_inner (𝕜 := ℂ) f g)

private theorem primitive_segment (f p : H) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ r in Ioc x y, p r) = rep f p y - rep f p x := by
  rw [rep_ftc f p x y hx hxy, intervalIntegral.integral_of_le hxy]

private theorem finite_parts (f p g q : H)
    (hf : rep f p =ᵐ[half] ⇑f) (hg : rep g q =ᵐ[half] ⇑g) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in Ioc 0 R, prod p g x) + (∫ x in Ioc 0 R, prod f q x) =
      conj (rep f p R) * rep g q R - conj (rep f p 0) * rep g q 0 := by
  let μ := volume.restrict (Ioc (0:ℝ) R)
  have sub : μ ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have int (v : H) : Integrable v μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      (interval_L2 (Lp.memLp v) le_rfl hR).1
  have hc : Integrable (fun x => conj (p x)) μ := by
    apply (int p).norm.mono'
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (int p).aestronglyMeasurable
    exact Eventually.of_forall fun x => by simp
  have ha : (∫ x in Ioc 0 R, conj (p x) * (∫ y in Ioc 0 x, q y)) =
      (∫ x in Ioc 0 R, prod p g x) - conj (rep f p R - rep f p 0) * rep g q 0 := by
    rw [← primitive_segment f p le_rfl hR, ← integral_conj, ← integral_mul_const,
      ← integral_sub ((prod_int p g).mono_measure sub) (hc.mul_const _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono sub hg] with x hx he
    rw [primitive_segment g q le_rfl hx.1.le, he, mul_sub]
    rfl
  have hb : (∫ y in Ioc 0 R, (∫ x in Ioc y R, conj (p x)) * q y) =
      conj (rep f p R) * (rep g q R - rep g q 0) - ∫ x in Ioc 0 R, prod f q x := by
    rw [← primitive_segment g q le_rfl hR, ← integral_const_mul,
      ← integral_sub ((int q).const_mul _) ((prod_int f q).mono_measure sub)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono sub hf] with y hy he
    rw [integral_conj, primitive_segment f p hy.1.le hy.2, he, map_sub, sub_mul]
    rfl
  have eq := ha.symm.trans ((triangle hc (int q)).trans hb)
  rw [map_sub] at eq
  linear_combination eq


private theorem prod_limit (f g : H) :
    Tendsto (fun R => ∫ x in Ioc (0:ℝ) R, prod f g x) atTop (𝓝 (inner ℂ f g)) := by
  have h : inner ℂ f g = ∫ x in Ioi (0:ℝ), prod f g x := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply']
    rfl
  rw [h]
  apply (intervalIntegral_tendsto_integral_Ioi 0 (prod_int f g) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact intervalIntegral.integral_of_le hR

/-- The boundary formula for any two compatible L² pairs, without a trace
condition at the finite endpoint. -/
theorem compatible_parts (f p g q : H)
    (hf : rep f p =ᵐ[half] ⇑f) (hg : rep g q =ᵐ[half] ⇑g) :
    inner ℂ p g + inner ℂ f q = -(conj (rep f p 0) * rep g q 0) := by
  let B := fun x => conj (rep f p x) * rep g q x
  have hi : Integrable B half := by
    apply (prod_int f g).congr
    filter_upwards [hf, hg] with x hx hy
    simp only [B, prod, hx, hy]
  have hl : Tendsto B atTop (𝓝 (inner ℂ p g + inner ℂ f q + B 0)) := by
    apply (((prod_limit p g).add (prod_limit f q)).add_const (B 0)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    dsimp only [B]
    rw [finite_parts f p g q hf hg R hR, sub_add_cancel]
  exact eq_neg_of_add_eq_zero_left (limit_zero hi hl)

/-- The two functions can be different. At least one of the traces must
vanish at the origin. -/
theorem by_parts_cross (d e : D) (i j : Fin 4)
    (h : i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) :
    inner ℂ (d.val i.succ) (e.val j.castSucc) =
      -inner ℂ (d.val i.castSucc) (e.val j.succ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [compatible_parts _ _ _ _ (d.property.1 i) (e.property.1 j)]
  change -(conj (boundary d.val i) * boundary e.val j) = 0
  rcases h with h | h | h | h
  · rw [h, d.property.2.1, map_zero, zero_mul, neg_zero]
  · rw [h, d.property.2.2, map_zero, zero_mul, neg_zero]
  · rw [h, e.property.2.1, mul_zero, neg_zero]
  · rw [h, e.property.2.2, mul_zero, neg_zero]

theorem by_parts (d : D) (i j : Fin 4)
    (h : i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) :
    inner ℂ (d.val i.succ) (d.val j.castSucc) =
      -inner ℂ (d.val i.castSucc) (d.val j.succ) :=
  by_parts_cross d d i j h

#print axioms compatible_parts
#print axioms by_parts_cross
#print axioms by_parts

end LengthGrowth.RotatingFront.Rows
