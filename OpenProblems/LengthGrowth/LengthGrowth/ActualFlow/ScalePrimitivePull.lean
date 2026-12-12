import LengthGrowth.ActualFlow.ScalePrimitive
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Pull back the velocity by a positive spatial dilation. Derivatives of K
remain physical derivatives and the volume factor is displayed explicitly. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

theorem scaled_integral (m x : ℝ) (F : ℝ → ℝ) :
    (∫ s in (0:ℝ)..m*x, F s) = m * ∫ y in (0:ℝ)..x, F (m*y) := by
  simpa only [smul_eq_mul, mul_zero] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) F m).symm

/-- The formula holds with the default derivative at points of nondifferentiability. -/
theorem scaled_deriv {m : ℝ} (hm : 0 < m) (v : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => v (y/m)) (m*x) = deriv v x / m := by
  simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ hm.ne']

def variationPull (m : ℝ) (K v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -K (m*x) * (deriv v x / m) + deriv K (m*x) * v x -
    2 * (m * ∫ y in (0:ℝ)..x, (deriv (deriv K) (m*y) + (K (m*y))^3) * v y)

def gNonlinPull (m : ℝ) (K v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -v x * (deriv v x / m) + m * ∫ y in (0:ℝ)..x,
    (deriv v y / m)^2 - 3 * (K (m*y))^2 * (v y)^2 - 2 * K (m*y) * (v y)^3 - (v y)^4 / 2

theorem variation_pull {m : ℝ} (hm : 0 < m) (K v : ℝ → ℝ) (x : ℝ) :
    Quarter.variation K (fun y => v (y/m)) (m*x) = variationPull m K v x := by
  rw [Quarter.variation, variationPull, scaled_integral m x]
  simp only [scaled_deriv hm, mul_div_cancel_left₀ _ hm.ne']

theorem gNonlin_pull {m : ℝ} (hm : 0 < m) (K v : ℝ → ℝ) (x : ℝ) :
    gNonlin K (fun y => v (y/m)) (m*x) = gNonlinPull m K v x := by
  rw [gNonlin, gNonlinPull, scaled_integral m x]
  simp only [scaled_deriv hm, mul_div_cancel_left₀ _ hm.ne']

theorem velocity_pull {m : ℝ} (hm : 0 < m) {K v : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (hv : ContDiff ℝ 2 v) (h0 : v 0 = 0) (x : ℝ) :
    Quarter.G (K + fun y => v (y/m)) (m*x) =
      Quarter.G K (m*x) + variationPull m K v x + gNonlinPull m K v x := by
  have h : ContDiff ℝ 2 (fun y => v (y/m)) := hv.comp (contDiff_id.div_const m)
  rw [velocity_expand hK h (by simp [h0]), variation_pull hm, gNonlin_pull hm]

theorem velocity_scaled {m : ℝ} (hm : 0 < m) (v : ℝ → ℝ) (x : ℝ) :
    Quarter.G (fun y => v (y/m)) (m*x) =
      -v x * (deriv v x / m) + m * ∫ y in (0:ℝ)..x,
        (deriv v y / m)^2 + (1 - (v y)^4)/2 := by
  rw [Quarter.G, scaled_integral m x]
  simp only [scaled_deriv hm, mul_div_cancel_left₀ _ hm.ne']

#print axioms scaled_integral
#print axioms scaled_deriv
#print axioms variation_pull
#print axioms gNonlin_pull
#print axioms velocity_pull
#print axioms velocity_scaled

end LengthGrowth.RotatingFront.Rows.Join
