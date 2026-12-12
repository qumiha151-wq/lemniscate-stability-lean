import LengthGrowth.ActualFlow.ModePair
import LengthGrowth.ActualFlow.ModeGreen

/-! The exact modal split and the local space-time L² estimate for the
whole lower-order forcing. The estimate uses the equation, so no
extra pointwise bounds on derivatives are required. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

def modeSin (ξ z : ℝ) := Real.sin (ξ*z)

theorem modeSin_cont (ξ : ℝ) : Continuous (modeSin ξ) := by
  unfold modeSin
  fun_prop

theorem modeSin_bound (ξ z : ℝ) : |modeSin ξ z| ≤ 1 := Real.abs_sin_le_one _

namespace UnitFlow
variable {R ω T : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem lower_ae :
    ∀ᵐ t ∂half, (fun z => Q t z + (l t)⁻¹ ^ 4 * W t 4 z) =ᵐ[endMeasure 1]
      fixedLower (l t) (W t) := by
  filter_upwards [h.pde] with t ht
  filter_upwards [ht] with z hz
  rw [hz,fixedRhs]
  ring

private theorem fourth_mem :
    ∀ᵐ t ∂half, MemLp (W t 4) 2 (endMeasure 1) := by
  filter_upwards [h.weak.space] with t ht
  simpa only [lengthAt,zero_mul,add_zero] using ht.mem

theorem mode_split :
    ∀ᵐ t ∂half, ∀ ξ : ℝ, Real.cos ξ = 0 →
      modePair (Q t) (modeSin ξ) = modePair (fixedLower (l t) (W t)) (modeSin ξ) -
        (l t)⁻¹ ^ 4 * ξ^4 * modePair (W t 0) (modeSin ξ) := by
  filter_upwards [h.lower_ae,h.fourth_mem,h.mode_four] with t he hm hf
  intro ξ hc
  have hs := read_mem (modeSin_cont ξ) 1
  have hi : Integrable (fun z => Q t z * modeSin ξ z) (endMeasure 1) :=
    (h.mode_mem t).integrable_mul hs
  have hj : Integrable (fun z => (l t)⁻¹ ^ 4 * (W t 4 z * modeSin ξ z)) (endMeasure 1) :=
    (hm.integrable_mul hs).const_mul ((l t)⁻¹ ^ 4)
  have heq : modePair (fixedLower (l t) (W t)) (modeSin ξ) =
      modePair (Q t) (modeSin ξ) + (l t)⁻¹ ^ 4 * modePair (W t 4) (modeSin ξ) := by
    unfold modePair
    rw [← integral_const_mul,← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [← hz]
    ring
  have hs₄ : modePair (W t 4) (modeSin ξ) = ξ^4 * modePair (W t 0) (modeSin ξ) :=
    hf ξ hc
  rw [heq,hs₄]
  ring

theorem drift_cont :
    Continuous (fun p : ℝ × ℝ => fixedDrift (l p.1) (W p.1) p.2) := by
  have hk : Continuous (fun p : ℝ × ℝ => W p.1 0 p.2) := h.weak.c₀
  have hp : Continuous (fun p : ℝ × ℝ => (l p.1)⁻¹ * W p.1 1 p.2) :=
    ((h.length.comp continuous_fst).inv₀ fun p => (zero_lt_one.trans_le (h.lower p.1)).ne').mul
      h.weak.c₁
  let F := fun t y => ((l t)⁻¹ * W t 1 y)^2 + (1 - (W t 0 y)^4)/2
  have hi : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop
  exact (hk.neg.mul hp).add ((h.length.comp continuous_fst).mul (moving_integral hi))

theorem lower_meas :
    Measurable (Function.uncurry (fun t => fixedLower (l t) (W t))) := by
  have hk : Measurable (fun p : ℝ × ℝ => W p.1 0 p.2) := h.weak.field 0
  have hp : Measurable (fun p : ℝ × ℝ => W p.1 1 p.2) := h.weak.field 1
  have hq : Measurable (fun p : ℝ × ℝ => W p.1 2 p.2) := h.weak.field 2
  have hl := h.length.measurable
  have hd := h.drift_cont.measurable
  have he : Measurable (fun t => fixedDrift (l t) (W t) 1) :=
    (h.drift_cont.comp (continuous_id'.prodMk continuous_const)).measurable
  have hl' : Measurable (fun p : ℝ × ℝ => (l p.1)⁻¹) := (hl.comp measurable_fst).inv
  have hp' := hl'.mul hp
  have hq' := (hl'.pow_const 2).mul hq
  have ha := hd.sub (measurable_snd.mul (he.comp measurable_fst))
  have hc (c : ℝ) : Measurable (fun _ : ℝ × ℝ => c) := measurable_const
  exact ((((((hc (-(5/2))).mul (hk.pow_const 2)).mul hq').sub
    (((hc 3).mul hk).mul (hp'.pow_const 2))).sub
    ((hc (1/2)).mul (hk.pow_const 5))).add ((hc (1/2)).mul hk)).add (ha.mul hp')

theorem lower_mem :
    ∀ᵐ t ∂half, MemLp (fixedLower (l t) (W t)) 2 (endMeasure 1) := by
  filter_upwards [h.lower_ae,h.fourth_mem] with t he hm
  exact ((h.mode_mem t).add (hm.const_mul ((l t)⁻¹ ^ 4))).ae_eq he

theorem lower_norm :
    ∀ᵐ t ∂half, endNorm 1 (fixedLower (l t) (W t)) ≤ endNorm 1 (Q t) + endNorm 1 (W t 4) := by
  filter_upwards [h.lower_ae,h.fourth_mem] with t he hm
  let c := (l t)⁻¹ ^ 4
  have hl := zero_lt_one.trans_le (h.lower t)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : c ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hl.le) (inv_le_one_of_one_le₀ (h.lower t))
  have heq : endNorm 1 (fixedLower (l t) (W t)) =
      endNorm 1 (Q t + fun z => c * W t 4 z) := by
    unfold endNorm
    apply congrArg Real.sqrt
    exact integral_congr_ae (he.symm.pow_const 2)
  rw [heq]
  refine (end_norm_add (h.mode_mem t) (hm.const_mul c)).trans (add_le_add le_rfl ?_)
  rw [read_scale c hc]
  exact mul_le_of_le_one_left (endNorm_nonneg _ _) hb

omit h in
private theorem window_le (T : ℝ) : endMeasure T ≤ half :=
  Measure.restrict_mono (fun _ hx => hx.1) le_rfl

theorem lower_square (ht : 0 < T) :
    IntegrableOn (fun t => (endNorm 1 (fixedLower (l t) (W t)))^2) (Ioc (0:ℝ) T) := by
  have hm := endNorm_meas (L := fun _ => 1) measurable_const h.lower_meas
  have hi : Integrable (fun t => (endNorm 1 (Q t))^2) (endMeasure T) := h.time T ht
  have hj : Integrable (fun t => (endNorm 1 (W t 4))^2) (endMeasure T) := h.space 4 T ht
  apply ((hi.add hj).const_mul (2:ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_mono (window_le T) h.lower_norm] with t hb
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (endNorm_nonneg _ _) hb 2).trans ?_
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (endNorm 1 (Q t) - endNorm 1 (W t 4))]

theorem lower_product (ht : 0 < T) :
    MemLp (Function.uncurry (fun t => fixedLower (l t) (W t))) 2
      ((endMeasure T).prod (endMeasure 1)) := by
  refine (memLp_two_iff_integrable_sq h.lower_meas.aestronglyMeasurable).mpr ?_
  apply (integrable_prod_iff (h.lower_meas.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_mono (window_le T) h.lower_mem] with t hm
    exact (memLp_two_iff_integrable_sq hm.1).mp hm
  apply (h.lower_square ht).integrable.congr
  filter_upwards with t
  rw [endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_congr_ae (Eventually.of_forall fun _ => (Real.norm_of_nonneg (sq_nonneg _)).symm)

theorem mode_lower_square_all (ht : 0 < T) (ξ : ℝ) :
    IntegrableOn (fun t => (modePair (fixedLower (l t) (W t)) (modeSin ξ))^2)
      (Ioc (0:ℝ) T) := by
  have hm := modePair_meas h.lower_meas (modeSin_cont ξ)
  refine (h.lower_square ht).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_mono (window_le T) h.lower_mem] with t he
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (modePair_bound he (modeSin_cont ξ) (modeSin_bound ξ)) 2

theorem mode_lower_square (ht : 0 < T) (ξ : ℝ) (_hc : Real.cos ξ = 0) :
    IntegrableOn (fun t => (modePair (fixedLower (l t) (W t)) (modeSin ξ))^2)
      (Ioc (0:ℝ) T) :=
  h.mode_lower_square_all ht ξ

#print axioms mode_split
#print axioms drift_cont
#print axioms lower_meas
#print axioms lower_mem
#print axioms lower_norm
#print axioms lower_square
#print axioms lower_product
#print axioms mode_lower_square_all
#print axioms mode_lower_square

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
