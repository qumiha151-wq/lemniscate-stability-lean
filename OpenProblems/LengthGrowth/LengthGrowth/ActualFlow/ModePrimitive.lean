import LengthGrowth.ActualFlow.EdgePrimitive
import LengthGrowth.ActualFlow.EndDerivative

/-! A weak time derivative on the positive half-line, tested strictly away
from the origin, recovers the original continuous scalar function up to
the additive constant of a locally absolutely continuous primitive. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem mode_zero {u v V : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : Continuous u) (hv : IntegrableOn v (Ioc 0 b))
    (hV : AbsolutelyContinuousOnInterval V 0 b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 b), HasDerivAt V (v t) t)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ t, deriv φ t * u t + φ t * v t ∂half) = 0)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hp : tsupport φ ⊆ Ioo 0 b) :
    (∫ t, deriv φ t * (u t - V t)) = 0 := by
  have ht : tsupport φ ⊆ Ioc 0 b := hp.trans Ioo_subset_Ioc_self
  have he {t : ℝ} (ht : t ∉ tsupport φ) : φ t = 0 ∧ deriv φ t = 0 :=
    ⟨not_ne_iff.mp (fun h => ht (subset_tsupport _ h)),
      not_ne_iff.mp (fun h => ht (support_deriv_subset h))⟩
  have hi : (∫ t in Ioc 0 b, deriv φ t * u t + φ t * v t) = 0 := by
    rw [← Measure.restrict_restrict_of_subset (μ := volume) (show Ioc 0 b ⊆ Ioi 0 from fun _ ht => ht.1)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t h => by
      obtain ⟨h₁,h₂⟩ := he (fun hm => h (ht hm))
      simp only [h₁, h₂, zero_mul, add_zero]]
    exact h φ hφ hc (fun _ hx => (hp hx).1)
  have hj : (∫ t in Ioc 0 b, deriv φ t * V t + φ t * v t) = 0 := by
    have hy : AbsolutelyContinuousOnInterval φ 0 b :=
      (show ContDiff ℝ 1 φ from hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    calc
      _ = ∫ t in Ioc 0 b, deriv φ t * V t + φ t * deriv V t := by
        apply integral_congr_ae
        filter_upwards [hd] with t ht
        rw [ht.deriv]
      _ = 0 := by
        have h₀ := (he (t := 0) (fun hm => (lt_irrefl _) (hp hm).1)).1
        have h₁ := (he (t := b) (fun hm => (lt_irrefl _) (hp hm).2)).1
        rw [← intervalIntegral.integral_of_le hb.le, hy.integral_deriv_mul_eq_sub hV,
          h₀,h₁,zero_mul,zero_mul,sub_zero]
  have i₁ : IntervalIntegrable (fun t => deriv φ t * u t) volume 0 b :=
    ((hφ.continuous_deriv (by simp)).mul hu).intervalIntegrable (μ := volume) 0 b
  have i₂ : IntervalIntegrable (fun t => deriv φ t * V t) volume 0 b :=
    ((hφ.continuous_deriv (by simp)).continuousOn.mul hV.continuousOn).intervalIntegrable (μ := volume)
  have i₃ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hv).continuousOn_mul
    hφ.continuous.continuousOn
  have sub : Function.support (fun t => deriv φ t * (u t - V t)) ⊆ Ioc 0 b := by
    intro t hn
    apply ht
    by_contra hh
    exact hn (by simp only [(he hh).2,zero_mul])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset sub,
    intervalIntegral.integral_of_le hb.le]
  rw [integral_add i₁.1 i₃.1] at hi
  rw [integral_add (i₂.1) i₃.1] at hj
  simp_rw [mul_sub]
  rw [integral_sub i₁.1 i₂.1]
  linarith

/-- Localize the residual, which now has zero distributional derivative.
The localized derivative only involves a smooth cutoff times a continuous
function, so the whole-line L² lemma is enough. -/
private theorem mode_constant {s T : ℝ} (hs : 0 < s) (ht : s ≤ T)
    {W : ℝ → ℝ} (hw : Continuous W)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 (2*T) →
      (∫ t, deriv φ t * W t) = 0) :
    ∀ x ∈ Icc s T, W x = W s := by
  let χ : ContDiffBump T := ⟨T-s/2, T-s/4, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hsχ : tsupport χ ⊆ Ioo 0 (2*T) := by
    rw [χ.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(T-s/4) ≤ x-T ∧ x-T ≤ T-s/4 at hx
    constructor <;> linarith
  have ho {x : ℝ} (hx : x ∈ Icc s T) : (χ : ℝ → ℝ) =ᶠ[𝓝 x] 1 := by
    apply χ.eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change -(T-s/2) < x-T ∧ x-T < T-s/2
    obtain ⟨_,_⟩ := hx
    constructor <;> linarith
  have h₁ : Continuous ((χ : ℝ → ℝ) * W) := χ.continuous.mul hw
  have h₂ : Continuous (deriv χ * W) := (hχ.continuous_deriv (by simp)).mul hw
  have hu : MemLp ((χ : ℝ → ℝ) * W) 2 volume :=
    h₁.memLp_of_hasCompactSupport χ.hasCompactSupport.mul_right
  have hv : MemLp (deriv χ * W) 2 volume :=
    h₂.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv.mul_right
  have hi : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • (((χ : ℝ → ℝ) * W) t)) = -(∫ t, φ t • ((deriv χ * W) t)) := by
    intro φ hφ hc
    have h₀ := h (φ * (χ : ℝ → ℝ)) (hφ.mul hχ) hc.mul_right
      (tsupport_mul_subset_right.trans hsχ)
    have ha : Integrable (fun t => deriv φ t * (((χ : ℝ → ℝ) * W) t)) volume :=
      ((hφ.continuous_deriv (by simp)).mul h₁).integrable_of_hasCompactSupport
        (hc.deriv.mul_right (f' := ((χ : ℝ → ℝ) * W)))
    have hb : Integrable (fun t => φ t * ((deriv χ * W) t)) volume :=
      (hφ.continuous.mul h₂).integrable_of_hasCompactSupport
        (hc.mul_right (f' := (deriv χ * W)))
    simp only [smul_eq_mul]
    apply eq_neg_of_add_eq_zero_left
    rw [← integral_add ha hb, ← h₀]
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_mul (hφ.differentiable (by simp) t) (hχ.differentiable (by simp) t)]
    simp only [Pi.mul_apply]
    ring
  obtain ⟨U,hU,he,huv⟩ := Edge.weak_primitive hu hv hi
  have eq := (Continuous.ae_eq_iff_eq volume hU h₁).mp he
  intro x hx
  have hz := huv s x
  rw [eq,Pi.mul_apply,Pi.mul_apply,(ho hx).eq_of_nhds,(ho (left_mem_Icc.mpr ht)).eq_of_nhds,
    Pi.one_apply,Pi.one_apply,one_mul,one_mul] at hz
  apply sub_eq_zero.mp
  refine hz.trans (intervalIntegral.integral_zero_ae ?_)
  filter_upwards with t ht'
  rw [uIoc_of_le hx.1] at ht'
  rw [Pi.mul_apply, (ho (x := t) ⟨ht'.1.le,ht'.2.trans hx.2⟩).deriv_eq]
  simp

/-- A weak scalar derivative tested inside positive times gives absolute
continuity and the asserted derivative on each interior time interval. -/
theorem mode_primitive {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : ∀ T : ℝ, 0 < T → IntegrableOn v (Ioc 0 T))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ t, deriv φ t * u t + φ t * v t ∂half) = 0)
    (s T : ℝ) (hs : 0 < s) (ht : s ≤ T) :
    AbsolutelyContinuousOnInterval u s T ∧
      ∀ᵐ t ∂volume.restrict (Ioc s T), HasDerivAt u (v t) t := by
  have hb : 0 < 2*T := by linarith
  let p := (Ioc 0 (2*T)).indicator v
  let V := fun x => ∫ t in (0:ℝ)..x, p t
  have hp : Integrable p volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hv _ hb)
  have hV : Continuous V := intervalIntegral.continuous_primitive
    (fun _ _ => hp.intervalIntegrable) 0
  have hac : AbsolutelyContinuousOnInterval V 0 (2*T) :=
    hp.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*T)), HasDerivAt V (v t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hp.locallyIntegrable)] with t ht hder
    specialize hder 0
    rwa [show p t = v t from indicator_of_mem ht _] at hder
  have eq : ∀ x ∈ Icc s T, (u - V) x = (u - V) s :=
    mode_constant hs ht (hu.sub hV) (mode_zero hb hu (hv _ hb) hac hd h)
  have hsub : Icc s T ⊆ Icc 0 (2*T) := Icc_subset_Icc hs.le (by linarith)
  constructor
  · have hw : ContDiffOn ℝ 1 (u - V) (uIcc s T) := by
      rw [uIcc_of_le ht]
      exact (contDiffOn_const (c := (u - V) s)).congr eq
    have hy := hac.mono (show uIcc s T ⊆ uIcc 0 (2*T) by
      rw [uIcc_of_le ht, uIcc_of_le hb.le]
      exact hsub)
    simpa only [sub_add_cancel] using hw.absolutelyContinuousOnInterval.add hy
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hp.locallyIntegrable)] with t ht hder
    have hv₁ : HasDerivAt V (v t) t := by
      have hp₁ : p t = v t := indicator_of_mem
        (show t ∈ Ioc 0 (2*T) from ⟨hs.trans ht.1,(hsub (Ioo_subset_Icc_self ht)).2⟩) _
      simpa only [hp₁] using hder 0
    refine (hv₁.const_add ((u - V) s)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact sub_eq_iff_eq_add.mp (eq x (Ioo_subset_Icc_self hx))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_primitive

