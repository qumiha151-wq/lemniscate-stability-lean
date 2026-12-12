import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Discrete positive integer Laplace samples determine a complex L² function on
the half-line. Polynomial tests after exponential compactification approximate
the indicators of arbitrary compact sets with one uniform integrable bound. -/

open MeasureTheory Set Filter Topology
open scoped NNReal Polynomial

noncomputable section

namespace LengthGrowth.RotatingFront.Rows

private def compactify (s : ℝ) : ℝ := Real.exp (-s)

private theorem compactify_cont : Continuous compactify :=
  Real.continuous_exp.comp continuous_id.neg

private theorem compactify_inj : Function.Injective compactify := by
  intro x y h
  exact neg_injective (Real.exp_injective h)

private theorem compactify_range :
    ∀ᵐ s ∂half, compactify s ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hs))⟩

private theorem compactify_mem : MemLp (fun s => (compactify s : ℂ)) 2 half := by
  have hc : Continuous (fun s => (compactify s : ℂ)) :=
    Complex.continuous_ofReal.comp compactify_cont
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi : Integrable compactify half := integrableOn_exp_neg_Ioi 0
  apply hi.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards [compactify_range] with s hs
  change ‖‖(compactify s : ℂ)‖ ^ 2‖ ≤ compactify s
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs.1, sq]
  exact mul_le_of_le_one_right hs.1 hs.2

private theorem polynomial_test {g : ℝ → ℂ} (hg : Integrable g half)
    (hm : ∀ n : ℕ, (∫ s, (compactify s : ℂ) ^ n * g s ∂half) = 0)
    (p : ℝ[X]) :
    Integrable (fun s => Complex.ofReal (p.eval (compactify s)) * g s) half ∧
      (∫ s, Complex.ofReal (p.eval (compactify s)) * g s ∂half) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Complex.ofReal_add, add_mul]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]⟩
  | monomial n a =>
    have hi : Integrable (fun s => (compactify s : ℂ) ^ n * g s) half := by
      apply hg.norm.mono' ((((Complex.continuous_ofReal.comp compactify_cont).pow n).aestronglyMeasurable).mul hg.1)
      filter_upwards [compactify_range] with s hs
      change ‖(compactify s : ℂ) ^ n * g s‖ ≤ ‖g s‖
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs.2)
    simp only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    exact ⟨hi.const_mul _, by rw [integral_const_mul, hm, mul_zero]⟩

/-- Uniformly bounded polynomial tests converging to an arbitrary closed-set
indicator at every point of the compactified range. -/
private theorem indicator_polynomials {K : Set ℝ} (hK : IsClosed K) :
    ∃ p : ℕ → ℝ[X], (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |(p n).eval x| ≤ 2) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (p n).eval x) atTop
        (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp : ∀ n, 0 < δ n := by intro n; unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : ℕ → ℝ → ℝ := fun n x => thickenedIndicator (hp n) K x
  have hc (n : ℕ) : Continuous (b n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hp n) K).continuous
  choose p he using fun n =>
    exists_polynomial_near_of_continuousOn 0 1 (b n) (hc n).continuousOn (δ n) (hp n)
  refine ⟨p, fun n x hx => ?_, fun x hx => ?_⟩
  · have hle : b n x ≤ 1 := by
      exact_mod_cast thickenedIndicator_le_one (hp n) K x
    have hz : 0 ≤ b n x := NNReal.coe_nonneg _
    have he' := abs_lt.mp (he n x hx)
    have hδ' : δ n ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by simp : (1:ℝ) ≤ (n : ℝ) + 1) |>.trans (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  · have hb : Tendsto (fun n => b n x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
      have hh := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hp hδ K) x
      rw [hK.closure_eq] at hh
      by_cases hxK : x ∈ K
      · simpa only [b, indicator_of_mem hxK, Function.comp_def, NNReal.coe_one] using
          (NNReal.continuous_coe.tendsto _).comp hh
      · simpa only [b, indicator_of_notMem hxK, Function.comp_def, NNReal.coe_zero] using
          (NNReal.continuous_coe.tendsto _).comp hh
    have lo := hb.sub hδ
    have hi := hb.add hδ
    rw [sub_zero] at lo
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
    · have := (abs_lt.mp (he n x hx)).1
      dsimp only
      linarith
    · have := (abs_lt.mp (he n x hx)).2
      dsimp only
      linarith

private theorem moments_unique {g : ℝ → ℂ} (hg : Integrable g half)
    (hm : ∀ n : ℕ, (∫ s, (compactify s : ℂ) ^ n * g s ∂half) = 0) :
    g =ᵐ[half] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hg
  intro K hK
  obtain ⟨p, hp, ht⟩ := indicator_polynomials (hK.image compactify_cont).isClosed
  let F : ℕ → ℝ → ℂ := fun n s => Complex.ofReal ((p n).eval (compactify s)) * g s
  have hi (n : ℕ) : Integrable (F n) half := (polynomial_test hg hm (p n)).1
  have hb (n : ℕ) : ∀ᵐ s ∂half, ‖F n s‖ ≤ 2 * ‖g s‖ := by
    filter_upwards [compactify_range] with s hs
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hp n _ hs) (norm_nonneg _)
  have hl : ∀ᵐ s ∂half, Tendsto (fun n => F n s) atTop (𝓝 (K.indicator g s)) := by
    filter_upwards [compactify_range] with s hs
    have ht' := ((Complex.continuous_ofReal.tendsto _).comp (ht _ hs)).mul_const (g s)
    have hm' : compactify s ∈ compactify '' K ↔ s ∈ K :=
      compactify_inj.mem_set_image
    by_cases h : s ∈ K
    · simpa only [F, Function.comp_def, indicator_of_mem h, indicator_of_mem (hm'.mpr h), Complex.ofReal_one,
        one_mul] using ht'
    · simpa only [F, Function.comp_def, indicator_of_notMem h, indicator_of_notMem (mt hm'.mp h),
        Complex.ofReal_zero, zero_mul] using ht'
  have hc := tendsto_integral_of_dominated_convergence (fun s => 2 * ‖g s‖)
    (fun n => (hi n).1) (hg.norm.const_mul 2) hb hl
  rw [integral_indicator hK.measurableSet] at hc
  have hz (n : ℕ) : (∫ s, F n s ∂half) = 0 := (polynomial_test hg hm (p n)).2
  simp_rw [hz] at hc
  exact (tendsto_const_nhds_iff.mp hc).symm

/-- Vanishing of the positive integer Laplace samples forces a complex L²
function on the positive half-line to vanish as an L² class. -/
theorem laplace_unique (f : H)
    (h : ∀ n : ℕ, (∫ s : ℝ, (Real.exp (-((n:ℝ) + 1) * s) : ℂ) * f s ∂half) = 0) :
    f = 0 := by
  let g : ℝ → ℂ := fun s => (compactify s : ℂ) * f s
  have hg : Integrable g half := compactify_mem.integrable_mul (Lp.memLp f)
  have hm (n : ℕ) : (∫ s, (compactify s : ℂ) ^ n * g s ∂half) = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) (h n)
    dsimp only [g, compactify]
    rw [← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, show (n : ℝ) * (-s) + -s = -((n : ℝ) + 1) * s by ring]
  apply Lp.ext
  filter_upwards [moments_unique hg hm, Lp.coeFn_zero ℂ 2 half] with s hs hz
  rw [hz]
  have hpos : (compactify s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp hs).resolve_left hpos

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.laplace_unique

