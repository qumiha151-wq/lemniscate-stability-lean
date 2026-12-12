import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! Exact mass and cosine moment for the closure correction. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

def potential (χ : ℝ → ℝ) (y : ℝ) : ℝ :=
  χ y * Real.sin y - (1/2) * deriv χ y * Real.cos y

def mode (χ : ℝ → ℝ) := deriv (potential χ)

variable {χ : ℝ → ℝ} {a b : ℝ}

private theorem potential_deriv (h : ContDiff ℝ 2 χ) (y : ℝ) :
    HasDerivAt (potential χ)
      ((χ y - (1/2) * deriv (deriv χ) y) * Real.cos y + (3/2) * deriv χ y * Real.sin y) y := by
  have d := (h.differentiable (by norm_num) y).hasDerivAt
  have h' : ContDiff ℝ 1 (deriv χ) := h.deriv'
  have d' := (h'.differentiable one_ne_zero y).hasDerivAt
  apply ((d.mul (Real.hasDerivAt_sin y)).sub
    ((d'.const_mul (1/2)).mul (Real.hasDerivAt_cos y))).congr_deriv
  ring

theorem mode_eq (h : ContDiff ℝ 2 χ) (y : ℝ) :
    mode χ y = (χ y - (1/2) * deriv (deriv χ) y) * Real.cos y +
      (3/2) * deriv χ y * Real.sin y :=
  (potential_deriv h y).deriv

theorem mode_continuous (h : ContDiff ℝ 2 χ) : Continuous (mode χ) := by
  have h' : ContDiff ℝ 1 (deriv χ) := h.deriv'
  have c₀ := h.continuous
  have c₁ := h'.continuous
  have c₂ := (contDiff_one_iff_deriv.mp h').2
  rw [show mode χ = _ from funext (mode_eq h)]
  fun_prop

theorem integral_mode (h : ContDiff ℝ 2 χ) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) :
    (∫ y in a..b, mode χ y) = 0 := by
  have hd (y : ℝ) : HasDerivAt (potential χ) (mode χ y) y := by
    rw [mode_eq h]
    exact potential_deriv h y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((mode_continuous h).intervalIntegrable ..)]
  simp [potential, ha, hb, hda, hdb]

/-- Differentiating this primitive leaves a positive half of the cutoff
in addition to the desired weighted integrand. -/
private def primitive (χ : ℝ → ℝ) (C y : ℝ) : ℝ :=
  (C - Real.cos y) * potential χ y + (1/2) * χ y * Real.sin y * Real.cos y

private theorem primitive_deriv (h : ContDiff ℝ 2 χ) (C y : ℝ) :
    HasDerivAt (primitive χ C) ((C - Real.cos y) * mode χ y + (1/2) * χ y) y := by
  have d := (h.differentiable (by norm_num) y).hasDerivAt
  have dp : HasDerivAt (potential χ) (mode χ y) y := by
    rw [mode_eq h]
    exact potential_deriv h y
  apply ((((Real.hasDerivAt_cos y).const_sub C).mul dp).add
    (((d.const_mul (1/2)).mul (Real.hasDerivAt_sin y)).mul (Real.hasDerivAt_cos y))).congr_deriv
  simp only [Pi.mul_apply, potential]
  linear_combination χ y / 2 * Real.sin_sq_add_cos_sq y

theorem integral_weight_mode (h : ContDiff ℝ 2 χ) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) (C : ℝ) :
    (∫ y in a..b, (C - Real.cos y) * mode χ y) = -(1/2) * ∫ y in a..b, χ y := by
  have c : Continuous (fun y => (C - Real.cos y) * mode χ y) :=
    (continuous_const.sub Real.continuous_cos).mul (mode_continuous h)
  have hw := c.intervalIntegrable a b (μ := MeasureTheory.volume)
  have hc := (h.continuous.const_mul (1/2)).intervalIntegrable a b (μ := MeasureTheory.volume)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => primitive_deriv h C y)
    (hw.add hc)
  rw [intervalIntegral.integral_add hw hc, intervalIntegral.integral_const_mul] at eq
  simp only [primitive, potential, ha, hb, hda, hdb, zero_mul, mul_zero,
    sub_zero, add_zero] at eq
  linarith only [eq]

#print axioms mode_eq
#print axioms integral_mode
#print axioms integral_weight_mode

end LengthGrowth.RotatingFront.Corrector
