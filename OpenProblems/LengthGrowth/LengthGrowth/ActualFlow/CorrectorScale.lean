import LengthGrowth.ActualFlow.CorrectorMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

def window (ζ : ℝ → ℝ) (q y : ℝ) := (-2*q) * ζ (q*y)

variable {ζ : ℝ → ℝ} {q M : ℝ}

theorem window_smooth (hζ : ContDiff ℝ ∞ ζ) (q : ℝ) :
    ContDiff ℝ ∞ (window ζ q) := by unfold window; fun_prop

theorem window_jet (hζ : ContDiff ℝ ∞ ζ) (q : ℝ) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (window ζ q) y = (-2*q) * (q^n * iteratedDeriv n ζ (q*y)) := by
  unfold window
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul (hζ.of_le (show (n:ℕ∞ω) ≤ ∞ by exact_mod_cast (le_top (a := (n:ENat))))) q]
  rfl

theorem window_bound (hζ : ContDiff ℝ ∞ ζ)
    (hb : ∀ n : ℕ, n ≤ 6 → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M)
    (hp : 0 < q) (hq : q ≤ 1) (y : ℝ) {j n : ℕ} (hj : j ≤ n) (hn : n ≤ 6) :
    |iteratedDeriv n (window ζ q) y| ≤ 2*q*(q^j*M) := by
  rw [window_jet hζ,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos hp,abs_mul,abs_of_pos (pow_pos hp _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_of_le_one hp.le hq hj) (hb n hn (q*y))
      (abs_nonneg _) (pow_nonneg hp.le _)) (by positivity)

theorem window_zero (hs : Function.support ζ ⊆ Ioo (1/4) (1/2)) (q y : ℝ)
    (hy : q*y < 1/4 ∨ 1/2 < q*y) : window ζ q =ᶠ[𝓝 y] 0 := by
  have h : ∀ᶠ x in 𝓝 y, q*x < 1/4 ∨ 1/2 < q*x := by
    have hc : Continuous (fun x : ℝ => q*x) := by fun_prop
    rcases hy with h|h
    · exact ((hc.tendsto y).eventually (gt_mem_nhds h)).mono fun _ hx => .inl hx
    · exact ((hc.tendsto y).eventually (lt_mem_nhds h)).mono fun _ hx => .inr hx
  filter_upwards [h] with x hx
  have e : ζ (q*x) = 0 := by
    by_contra he
    have hh : q*x ∈ Ioo (1/4:ℝ) (1/2) := hs he
    exact hx.elim (not_lt.mpr hh.1.le) (not_lt.mpr hh.2.le)
  simp [window,e]

theorem mode_support (hs : Function.support ζ ⊆ Ioo (1/4) (1/2)) (q y : ℝ)
    (hy : q*y < 1/4 ∨ 1/2 < q*y) : mode (window ζ q) =ᶠ[𝓝 y] 0 := by
  have hw := window_zero hs q y hy
  have e : potential (window ζ q) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hw,hw.deriv] with x hx hd
    simp [potential,hx,hd]
  simpa [mode] using e.deriv

theorem exact_calibration (hζ : ContDiff ℝ ∞ ζ)
    (hs : Function.support ζ ⊆ Ioo (1/4) (1/2))
    (hi : (∫ y in (0:ℝ)..1, ζ y) = 1) (hp : 0 < q) :
    (∫ y in (0:ℝ)..q⁻¹, mode (window ζ q) y) = 0 ∧
      ∀ C : ℝ, (∫ y in (0:ℝ)..q⁻¹, (C-Real.cos y) * mode (window ζ q) y) = 1 := by
  have hw : ContDiff ℝ 2 (window ζ q) := (window_smooth hζ q).of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (2:ENat))))
  have e := window_zero hs q 0 (by norm_num)
  have g := window_zero hs q q⁻¹ (by rw [mul_inv_cancel₀ hp.ne']; norm_num)
  have e' : deriv (window ζ q) 0 = 0 := by simpa using e.deriv_eq
  have g' : deriv (window ζ q) q⁻¹ = 0 := by simpa using g.deriv_eq
  refine ⟨integral_mode hw e.eq_of_nhds g.eq_of_nhds e' g',fun C => ?_⟩
  rw [integral_weight_mode hw e.eq_of_nhds g.eq_of_nhds e' g' C]
  unfold window
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left ζ hp.ne',
    mul_zero,mul_inv_cancel₀ hp.ne',hi,smul_eq_mul]
  field_simp

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.exact_calibration
