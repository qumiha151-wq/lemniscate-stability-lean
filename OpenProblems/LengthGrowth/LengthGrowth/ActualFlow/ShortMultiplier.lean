import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar Fourier symbol estimates for the constant fourth-order part.
The bounds concern individual frequencies. They use neither an operator
domain nor an assertion that a half-line resolvent exists. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Multiplier

def quartic (ξ : ℝ) : ℝ := ξ^4 - 5/2*ξ^2 + 2

def symbol (z : ℂ) (ξ : ℝ) : ℂ := z + (quartic ξ : ℂ)

theorem symbol_eq (z : ℂ) (ξ : ℝ) :
    symbol z ξ = z + (ξ:ℂ)^4 - 5/2*(ξ:ℂ)^2 + 2 := by
  unfold symbol quartic
  push_cast
  ring

theorem quartic_gap (ξ : ℝ) : 7/16 ≤ quartic ξ := by
  unfold quartic
  nlinarith only [sq_nonneg (ξ^2 - 5/4)]

variable {z : ℂ} (hz : -1/4 ≤ z.re) (ξ : ℝ)
include hz

theorem real_lower : quartic ξ - 1/4 ≤ ‖symbol z ξ‖ := by
  have r := Complex.re_le_norm (symbol z ξ)
  rw [symbol, Complex.add_re, Complex.ofReal_re] at r
  exact le_trans (by linarith only [hz]) r

theorem gap : 3/16 ≤ ‖symbol z ξ‖ := by
  linarith only [real_lower hz ξ, quartic_gap ξ]

theorem positive : 0 < ‖symbol z ξ‖ := by linarith only [gap hz ξ]

/-- This is stronger than the constant 8 needed for the first derivative. -/
theorem first_derivative : |ξ| / ‖symbol z ξ‖ ≤ 61/10 := by
  rw [div_le_iff₀ (positive hz ξ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (real_lower hz ξ) (by norm_num : (0:ℝ) ≤ 61/10))
  unfold quartic
  nlinarith only [sq_abs ξ, sq_nonneg (|ξ|-1), sq_nonneg (ξ^2 - 5/4 - 5/122)]

theorem first_le_eight : |ξ| / ‖symbol z ξ‖ ≤ 8 :=
  (first_derivative hz ξ).trans (by norm_num)

theorem drift_fraction {ω : ℝ} (hw : |ω| ≤ 1/8) :
    |ω| * (|ξ| / ‖symbol z ξ‖) ≤ 61/80 := by
  exact (mul_le_mul hw (first_derivative hz ξ) (by positivity) (by norm_num)).trans (by norm_num)

/-- The possible loss in comparing the two complex norms is at most 1/16. -/
theorem parameter : ‖z‖ ≤ ‖symbol z ξ‖ + 1/16 := by
  have eqn : ‖symbol z ξ‖^2 - ‖z‖^2 = quartic ξ * (quartic ξ + 2*z.re) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [symbol, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hq := quartic_gap ξ
  have lower : -(7/256:ℝ) ≤ quartic ξ * (quartic ξ + 2*z.re) := by
    nlinarith only [hz, hq]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [eqn, lower, gap hz ξ]

theorem weight : 1 + ‖z‖ + ξ^4 ≤ 16 * ‖symbol z ξ‖ := by
  have hq : ξ^4 + 17/16 ≤ 15 * (quartic ξ - 1/4) := by
    unfold quartic
    nlinarith only [sq_nonneg (ξ^2 - 5/4 - 5/56)]
  linarith only [hq, real_lower hz ξ, parameter hz ξ]

theorem lower : 1/16 * (1 + ‖z‖ + ξ^4) ≤ ‖symbol z ξ‖ := by
  linarith only [weight hz ξ]

omit hz in
private theorem interpolate {C D E F θ : ℝ}
    (hc : 0 < C) (hd : 0 < D) (he : 0 < E) (hf : 0 ≤ F)
    (hE : E ≤ C*D) (hF : F ≤ C*D) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    F^θ / D ≤ C * E^(θ-1) := by
  calc
    _ ≤ (C*D)^θ / D := div_le_div_of_nonneg_right (Real.rpow_le_rpow hf hF ht) hd.le
    _ = C * (C*D)^(θ-1) := by
      rw [Real.rpow_sub_one (by positivity : C*D ≠ 0)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he hE (sub_nonpos.mpr ht')) hc.le

/-- Derivative multipliers through order four, including order zero. -/
theorem derivative {j : ℕ} (hj : j ≤ 4) :
    |ξ|^j / ‖symbol z ξ‖ ≤ 16 * (1 + ‖z‖)^((j:ℝ)/4 - 1) := by
  have h := weight hz ξ
  have e : (|ξ|^4)^((j:ℝ)/4) = |ξ|^j := by
    rw [← Real.rpow_natCast_mul (abs_nonneg ξ) 4,
      show ((4:ℕ):ℝ) * ((j:ℝ)/4) = (j:ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← e]
  refine interpolate (by norm_num) (positive hz ξ) (by positivity) (by positivity)
    (by linarith only [h, show 0 ≤ ξ^4 by positivity]) ?_ (by positivity) ?_
  · rw [show |ξ|^4 = ξ^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]]
    linarith only [h, norm_nonneg z]
  · have e' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
    linarith only [e']

/-- Inhomogeneous Sobolev weight, with the same power of the parameter. -/
theorem sobolev {j : ℕ} (hj : j ≤ 4) :
    (1+ξ^2)^((j:ℝ)/2) / ‖symbol z ξ‖ ≤ 32 * (1 + ‖z‖)^((j:ℝ)/4 - 1) := by
  have h := weight hz ξ
  have e : ((1+ξ^2)^2)^((j:ℝ)/4) = (1+ξ^2)^((j:ℝ)/2) := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1+ξ^2) 2,
      show ((2:ℕ):ℝ) * ((j:ℝ)/4) = (j:ℝ)/2 by push_cast; ring]
  rw [← e]
  refine interpolate (by norm_num) (positive hz ξ) (by positivity) (by positivity)
    (by linarith only [h, show 0 ≤ ξ^4 by positivity, norm_nonneg z]) ?_ (by positivity) ?_
  · nlinarith only [h, sq_nonneg (1-ξ^2), norm_nonneg z]
  · have e' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
    linarith only [e']

end LengthGrowth.RotatingFront.Multiplier

#print axioms LengthGrowth.RotatingFront.Multiplier.first_derivative
#print axioms LengthGrowth.RotatingFront.Multiplier.first_le_eight
#print axioms LengthGrowth.RotatingFront.Multiplier.drift_fraction
#print axioms LengthGrowth.RotatingFront.Multiplier.lower
#print axioms LengthGrowth.RotatingFront.Multiplier.derivative
#print axioms LengthGrowth.RotatingFront.Multiplier.sobolev
