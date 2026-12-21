import Migration.Carrier.FrameProduct

/-! # Cancellation of the carrier force and an explicit remainder in the modulation derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

/-- Scalar projection on the stationary wave normal. -/
def transverse (x : ℝ) (z : ℂ) := (conj (T x) * z).im

theorem transverse_eq (x : ℝ) (z : ℂ) :
    transverse x z = tx x*z.im - ty x*z.re := by
  simp [transverse,T,Complex.mul_im]
  ring

/-- All terms have weight at least two with weights 1, 2, 3 for q, a, b. -/
def rest (x : ℝ) (q a b : ℂ) :=
  b.im - 3*q.re*a.im - a.re*(k x+q.im) + 2*q.re^2*(k x+q.im) +
    3/2*k x*q.im^2 + q.im^3/2

theorem separate (x : ℝ) (q a b : ℂ) :
    cubic (q+axis (k x)) (a+axis (p x)) (b+axis (-(k x)^3/2)) =
      -3*stress * transverse x (conj q) + rest x q a b := by
  rw [transverse_eq,tx,ty]
  simp only [cubic,axis,rest,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.conj_re]
  field_simp [stress_pos.ne']
  ring

theorem speed_product (h : deriv γ = Z*T) (x : ℝ) : Flow.speed γ x = ‖Z x‖ := by
  rw [Flow.speed,h,Pi.mul_apply,norm_mul,T_norm,mul_one]

theorem force_product {a b : ℂ} (h : deriv γ = Z*T) (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0)
    (u : HasDerivAt (logSlope Z) a x) (w : HasDerivAt (deriv (logSlope Z)) b x) :
    ‖Z x‖^3 * Flow.force γ x =
      -3*stress * transverse x (conj (logSlope Z x)) + rest x (logSlope Z x) a b := by
  rw [← speed_product h,← separate]
  apply force_cubic
  · rw [h]; exact d.mul T_smooth
  · rw [h,Pi.mul_apply]; exact mul_ne_zero v (T_ne _)
  · rw [h]; exact (product_slope d v).eq_of_nhds
  · rw [h]; exact product_first d v u
  rw [h]; exact product_second d v w

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.separate
#print axioms MigrationGeometry.Carrier.Modulation.force_product
