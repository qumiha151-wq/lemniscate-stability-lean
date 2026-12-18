import SolitonClassification.Paired.Coefficients

/-! # Completing two squares in the presence of rotation -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

theorem envelope {z : ℝ} (l : 0 ≤ z) (h : z ≤ 1) :
    (1+0.1*z^2)*(1-z^2) ≤ (1.03-0.36*z^2)*(1-0.125*z-0.375*z^2) ∧
    z*(1-z^2) ≤ 0.5*(1-0.125*z-0.375*z^2) := by
  have i : 0 ≤ z^3 := pow_nonneg l 3
  have j : 0 ≤ z^4 := pow_nonneg l 4
  constructor
  · linarith only [i,j,sq_nonneg (z-103/246)]
  linarith only [h,mul_nonneg l (sq_nonneg (z-0.66)),sq_nonneg (z-0.66)]

theorem poly_bound {z c r : ℝ} (l : 0 ≤ z) (h : z ≤ 1)
    (c0 : c^2=1-z^2) (rp : r^2 ≤ 0.25*z+0.75*z^2) :
    c^2*(1+0.1*z^2) ≤ (1.03-0.36*z^2)*(1-r^2/2) ∧
    c^2*0.081*z^2 ≤ 0.041*z*(1-r^2/2) := by
  have t : z^2 ≤ 1 := by nlinarith
  have k : 0 ≤ 1-0.125*z-0.375*z^2 := by linarith
  have e : 1-0.125*z-0.375*z^2 ≤ 1-r^2/2 := by linarith
  have m := envelope l h
  rw [c0]
  constructor
  · linarith only [m.1,mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1.03-0.36*z^2)]
  linarith only [mul_le_mul_of_nonneg_left m.2 l,mul_le_mul_of_nonneg_left e l,
    mul_nonneg l k]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- Dual quadratic estimate, with its positive denominator cleared. -/
def Dual (r f c A h N : ℝ) : Prop :=
  c^2*((1+f)*A^2-2*A*r*h+2*h^2) ≤ N*(1+f-r^2/2)

theorem dual_majorant {z c r A f h U : ℝ} (cf : c^2=1-z^2)
    (i : 0 ≤ z) (j : z ≤ 1) (rp : r^2 ≤ 0.25*z+0.75*z^2) (nn : 0 ≤ A)
    (fn : 0 ≤ f) (hs : h^2 ≤ 0.0225*z^2) (sg : -0.06*z^2 ≤ r*h)
    (v : (1+f)*c^2*(1+0.1*z^2) ≤ U*(1+f-r^2/2)) :
    Dual r f c A h (U*A^2+0.041*z) := by
  have y : -2*A*r*h ≤ (0.1*A^2+0.036)*z^2 := by
    linarith only [mul_le_mul_of_nonneg_left sg nn,
      mul_nonneg (sq_nonneg (A-0.6)) (sq_nonneg z)]
  have p : (1+f)*A^2-2*A*r*h+2*h^2 ≤ (1+f)*(1+0.1*z^2)*A^2+0.081*z^2 := by
    linarith only [y,hs,mul_nonneg fn (sq_nonneg (A*z))]
  unfold Dual
  linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg c),mul_le_mul_of_nonneg_right v
    (sq_nonneg A),(poly_bound i j cf rp).2,mul_nonneg fn i]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

def first (a ω₀ t k : ℝ) := (1.03-0.36*(t^2)^2)*(mix a ω₀*k)^2+0.041*t^2
def second (a ω₀ t k : ℝ) := 1.56*(1-t^4)*(mix a ω₀*k)^2+0.041*t^2

variable {a ω₀ t f k c : ℝ} (b : Band a ω₀) (h : Box a t)
    (kn : 0 ≤ k) (cf : c^2=1-t^4)
include b h kn cf

theorem first_bound (fn : 0 ≤ f) :
    Dual (rho a t) f c (mix a ω₀*k) (adj a ω₀ t) (first a ω₀ t k) := by
  have z : t^2 ≤ 1 := by nlinarith [h.zero,h.one]
  have e : c^2=1-(t^2)^2 := by rw [cf];ring
  have w := adj_bounds b h
  apply dual_majorant e (sq_nonneg t) z (rho_shape h) (mul_nonneg (mix_pos b).le kn) fn w.1 w.2
  have u : 0 ≤ 1.03-0.36*(t^2)^2 := by nlinarith [sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left
    (poly_bound (sq_nonneg t) z e (rho_shape h)).1 (show 0 ≤ 1+f by positivity),
    mul_nonneg (mul_nonneg u fn) (sq_nonneg (rho a t))]

theorem second_bound (fn : 0.7 ≤ f) :
    Dual (rho a t) f c (mix a ω₀*k) (adj a ω₀ t) (second a ω₀ t k) := by
  have z : t^2 ≤ 1 := by nlinarith [h.zero,h.one]
  have e : c^2=1-(t^2)^2 := by rw [cf];ring
  have w := adj_bounds b h
  apply dual_majorant e (sq_nonneg t) z (rho_shape h) (mul_nonneg (mix_pos b).le kn)
    (by linarith : 0 ≤ f) w.1 w.2
  have i : rho a t ^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h.rho_bound 2
  have j : (1+f)*(1+0.1*(t^2)^2) ≤ 1.56*(1+f-rho a t^2/2) := by
    have q : (t^2)^2 ≤ 1 := by nlinarith [sq_nonneg t]
    linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 1+f by linarith)]
  rw [←cf]
  linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg c)]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- The extra projection provides a quadratic term in the angular rate.
The two squares below use the same metric as the determinant. -/
theorem absorb_rotation {r f c A h τ W : ℝ} (β n y : ℝ)
    (tp : 0 < τ) (fn : 0 ≤ f) (rn : |r| ≤ 1) (b : Dual r f c A h (4*τ*W)) :
    0 ≤ τ*form r f n y+β*c*(A*n-h*y)+β^2*W := by
  have ir : r^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) rn 2
  have d : 0 < 2*(1+f)-r^2 := by linarith
  apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) tp) d)
  unfold form
  unfold Dual at b
  linarith only [
    mul_nonneg d.le (sq_nonneg (2*τ*n-τ*r*y+β*c*A)),
    sq_nonneg (τ*(2*(1+f)-r^2)*y+β*c*(A*r-2*h)),
    mul_le_mul_of_nonneg_left b (sq_nonneg β)]

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.poly_bound
#print axioms ClosedSimilarity.Paired.dual_majorant
#print axioms ClosedSimilarity.Paired.first_bound
#print axioms ClosedSimilarity.Paired.second_bound
#print axioms ClosedSimilarity.Paired.absorb_rotation
