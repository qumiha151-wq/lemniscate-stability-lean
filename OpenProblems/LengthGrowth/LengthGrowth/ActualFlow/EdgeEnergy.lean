import LengthGrowth.ActualFlow.RowsDomain
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Filter Set Topology

namespace LengthGrowth.RotatingFront.Rows.Edge

set_option maxHeartbeats 800000

variable {V : Submodule ℂ Jet}

private theorem energy_difference (J B K : V →L[ℂ] H)
    (h : ∀ d e : V, inner ℂ (B d) (B e) = inner ℂ (J d) (K e)) (d e : V) :
    ‖B d‖ ^ 2 - ‖B e‖ ^ 2 = (inner ℂ (J d - J e) (K d + K e)).re := by
  have hdd : (inner ℂ (B d) (B d)).re = ‖B d‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hee : (inner ℂ (B e) (B e)).re = ‖B e‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hde : (inner ℂ (B d) (B e)).re = (inner ℂ (B e) (B d)).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [inner_sub_left, inner_add_right, inner_add_right, ← h, ← h, ← h, ← h,
    Complex.sub_re, Complex.add_re, Complex.add_re, hdd, hee, hde]
  ring

private theorem smul_re_inner (x y : H) (r : ℝ) :
    (inner ℂ (r • x) y).re = r • (inner ℂ x y).re := by
  have he : inner ℂ (r • x) y = r • inner ℂ x y := by
    simpa only [Complex.coe_smul] using! inner_smul_real_left (𝕜 := ℂ) x y r
  rw [he, Complex.smul_re]

/-- The slope of the energy is computed using only the derivative of the
observed state J u. There is no differentiability assumption on u itself. -/
theorem energy_deriv (J B K : V →L[ℂ] H)
    (h : ∀ d e : V, inner ℂ (B d) (B e) = inner ℂ (J d) (K e))
    {u : ℝ → V} {v : ℝ → H} (hu : Continuous u)
    (hv : ∀ t, HasDerivAt (fun r => J (u r)) (v t) t) (t : ℝ) :
    HasDerivAt (fun r => ‖B (u r)‖ ^ 2) (2 * (inner ℂ (v t) (K (u t))).re) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hJ := hasDerivAt_iff_tendsto_slope.mp (hv t)
  have hK : Tendsto (fun r => K (u r) + K (u t)) (𝓝[≠] t) (𝓝 (K (u t) + K (u t))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((K.continuous.comp hu).tendsto t).add tendsto_const_nhds)
  have hp := (Complex.continuous_re.tendsto _).comp (hJ.inner (𝕜 := ℂ) hK)
  rw [inner_add_right, Complex.add_re, ← two_mul] at hp
  apply hp.congr'
  filter_upwards with r
  simp only [Function.comp_apply, slope_def_module, smul_re_inner,
    energy_difference J B K h]

private theorem product_integral {u : ℝ → V} {v : ℝ → H}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ t, ‖v t‖ * ‖u t‖) ≤ ‖hv.toLp v‖ * ‖hu.toLp u‖ := by
  let f := hv.norm.toLp _
  let g := hu.norm.toLp _
  have he : (∫ t, ‖v t‖ * ‖u t‖) = inner ℝ f g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.norm.coeFn_toLp, hu.norm.coeFn_toLp] with t hvt hut
    dsimp only [f, g]
    rw [Real.inner_apply, hvt, hut]
  rw [he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_inner_le_norm (𝕜 := ℝ) f g).trans
  dsimp only [f, g]
  simp only [Lp.norm_toLp, eLpNorm_norm, le_refl]

/-- If d is integrable on the entire real line, a bound on its total
variation controls it pointwise. A positive constant lower bound would
contradict integrability on a space of infinite measure. -/
private theorem trace_upper {d p b : ℝ → ℝ} (hi : Integrable d volume)
    (hd : ∀ t, HasDerivAt d (p t) t) (hp : Continuous p) (hb : Integrable b volume)
    (hpb : ∀ t, ‖p t‖ ≤ b t) (t : ℝ) : d t ≤ ∫ s, b s := by
  have hn : 0 ≤ᵐ[volume] b := Eventually.of_forall fun s => (norm_nonneg _).trans (hpb s)
  have step (s : ℝ) : d t - d s ≤ ∫ r, b r := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hp.intervalIntegrable s t)]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    exact (norm_integral_le_of_norm_le hb.integrableOn (Eventually.of_forall hpb)).trans
      (setIntegral_le_integral hb hn)
  by_contra! ht
  let c := d t - ∫ s, b s
  have hc : 0 < c := sub_pos.mpr ht
  have hi' : Integrable (fun _ : ℝ => c) volume := by
    apply hi.mono' aestronglyMeasurable_const
    filter_upwards with s
    rw [Real.norm_of_nonneg hc.le]
    exact sub_le_comm.mp (step s)
  have : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure hc.ne').mp hi'
  exact (measure_lt_top (volume : Measure ℝ) univ).ne Real.volume_univ

/-- A pointwise energy estimate from the two time L² norms. -/
theorem energy_bound (J B K : V →L[ℂ] H)
    (h : ∀ d e : V, inner ℂ (B d) (B e) = inner ℂ (J d) (K e))
    {u : ℝ → V} {v : ℝ → H} (hu : Continuous u) (hu2 : MemLp u 2 volume)
    (hc : Continuous v) (hv2 : MemLp v 2 volume)
    (hv : ∀ t, HasDerivAt (fun r => J (u r)) (v t) t) (t : ℝ) :
    ‖B (u t)‖ ^ 2 ≤ 2 * ‖hv2.toLp v‖ * ‖K‖ * ‖hu2.toLp u‖ := by
  let p (r : ℝ) := 2 * (inner ℂ (v r) (K (u r))).re
  let b (r : ℝ) := (2 * ‖K‖) * (‖v r‖ * ‖u r‖)
  have hb : Integrable b volume :=
    (hv2.norm.integrable_mul hu2.norm).const_mul (2 * ‖K‖)
  have hi : Integrable (fun r => ‖B (u r)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (B.comp_memLp' hu2).1).mp (B.comp_memLp' hu2)
  have hp : Continuous p :=
    continuous_const.mul (Complex.continuous_re.comp (hc.inner (𝕜 := ℂ) (K.continuous.comp hu)))
  have hpb (r : ℝ) : ‖p r‖ ≤ b r := by
    dsimp only [p, b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * (‖v r‖ * (‖K‖ * ‖u r‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
      _ = _ := by ring
  apply (trace_upper hi (energy_deriv J B K h hu hv) hp hb hpb t).trans
  dsimp only [b]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (product_integral hu2 hv2)
    (by positivity : 0 ≤ 2 * ‖K‖)).trans (le_of_eq (by ring))

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.energy_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Edge.energy_bound

