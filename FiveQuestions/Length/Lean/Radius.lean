module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Logarithmic barriers for the rescaled positive-stress equation. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.Radius

/-- The speed constraint and distance from a farthest point give an
    affine upper bound for the stress in the visible arclength. -/
theorem farthest {s r R M u g b : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hle : b - r ≤ s)
    (hb : r ≤ b) (hb' : b ≤ R)
    (hm : u + r^2 ≤ M) (hg : g = M-b^2) : u ≤ g+2*R*s := by
  have h := mul_le_mul hle (show b+r ≤ 2*R by linarith)
    (show 0 ≤ b+r by linarith) hs
  nlinarith only [h,hm,hg]

/-- Integrate the critical moment from the farthest point over an
    arbitrary segment of arclength L. Here c = 2 sqrt M_bound. -/
theorem critical_integral {f : ℝ → ℝ} {g c L : ℝ}
    (hg : 0 < g) (hc : 0 < c) (hL : 0 ≤ L)
    (hf : IntervalIntegrable f volume 0 L)
    (h : ∀ s ∈ Icc 0 L, 1 / (g+c*s) ≤ f s) :
    Real.log (1+c*L/g) / c ≤ ∫ s in (0:ℝ)..L, f s := by
  let y := fun s : ℝ => Real.log (g + c*s)
  have hn : ∀ s ∈ uIcc (0:ℝ) L, g+c*s ≠ 0 := by
    rw [uIcc_of_le hL]
    exact fun s hs => (add_pos_of_pos_of_nonneg hg (mul_nonneg hc.le hs.1)).ne'
  have hi : IntervalIntegrable (fun s : ℝ => c / (g+c*s)) volume 0 L :=
    (continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hn).intervalIntegrable
  have hd : ∀ s ∈ uIcc (0:ℝ) L, HasDerivAt y (c/(g+c*s)) s := by
    intro s hs
    simpa only [y,mul_one] using
      ((((hasDerivAt_id' s).const_mul c).const_add g).log (hn s hs))
  have hi' := intervalIntegral.integral_mono_on hL hi (hf.const_mul c) (by
    intro s hs
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (h s hs) hc.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    intervalIntegral.integral_const_mul] at hi'
  have hl : 1+c*L/g = (g+c*L)/g := by field_simp
  rw [hl, Real.log_div (by positivity) hg.ne', div_le_iff₀ hc, mul_comm (∫ s in (0:ℝ)..L, f s) c]
  simpa only [y, mul_zero,add_zero] using hi'

/-- Complete the square after substituting rho_a = -F_a - 2 Z dot Z_a.
    The input v bounds rho times the squared scalar product. -/
theorem log_gradient {r f p z v h : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hv : r*z^2 ≤ v) (hρ : h = -p-2*z) :
    r*(r+f)/2*(p/f)^2 - 2*v/(r+f) ≤ r^2*p^2/f^2-r*h*p/f := by
  have hy : 0 ≤ r * ((r+f)*p+2*z*f)^2 := by positivity
  rw [hρ]
  apply le_of_mul_le_mul_right _ (show 0 < 2*f^2*(r+f) by positivity)
  field_simp
  nlinarith only [hy, mul_le_mul_of_nonneg_left hv (sq_nonneg f)]

/-- Where the deficit is small, the spatial coefficient in the
    logarithmic energy is bounded uniformly away from zero. -/
theorem passage {r f d : ℝ} (hd : 0 < d) (hg : d ≤ r+f) (hf : f ≤ d/2) :
    d^2/4 ≤ r*(r+f)/2 := by
  nlinarith only [mul_le_mul (show d/2 ≤ r by linarith) hg hd.le (show 0 ≤ r by linarith)]

/-- The cost of a crossing from 2 eps to sqrt eps. -/
theorem crossing {e a b : ℝ} (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (hae : a ≤ 2*e) (heb : e ≤ b^2) (hes : 4 * Real.log 2 ≤ -Real.log e) :
    (Real.log e)^2/16 ≤ (Real.log b - Real.log a)^2 := by
  have h₁ := Real.log_le_log ha hae
  have h₂ := Real.log_le_log he heb
  rw [Real.log_mul (by norm_num) he.ne'] at h₁
  rw [pow_two,Real.log_mul hb.ne' hb.ne'] at h₂
  have h₃ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hu : -Real.log e / 4 ≤ Real.log b - Real.log a := by linarith
  nlinarith only [mul_self_le_mul_self (show 0 ≤ -Real.log e / 4 by linarith) hu]

/-- Total bad-time length, from the integrated logarithmic inequality. -/
theorem bad_intervals {b t k C : ℝ} (ht : 1 ≤ t) (hk : 0 < k) (hc : 0 ≤ C)
    (h : k*t^2*b ≤ C*(1+t)) : b ≤ 2*C/(k*t) := by
  have ht' : 0 < t := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht'
  nlinarith only [h, mul_le_mul_of_nonneg_left ht hc]

/-- Close the forward and backward integrated estimates together.
    The two error terms use the same small time-integrated coefficient. -/
theorem close_both {A B I J k h : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hk : 1 ≤ k)
    (hf : A+I/2 ≤ (k/2-1)*J+h)
    (hg : B+J/2 ≤ I/(4*k)+h)
    (hs : (1+k)*h ≤ (A+B)/2) :
    A = 0 ∧ B = 0 ∧ I = 0 ∧ J = 0 := by
  have hk' : 0 < k := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hg hk'.le
  rw [mul_add k (I/(4*k)), show k * (I/(4*k)) = I/4 by field_simp] at h₁
  have h₂ : (A+B)/2+I/4+J ≤ 0 := by
    nlinarith only [hf,h₁,hs,mul_le_mul_of_nonneg_right hk hb]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- A sum of half-step costs is controlled independently of the
    interval length. The step factor controls the square root of the gap. -/
theorem displacement {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (p : ℕ → ℝ) (h : ∀ i, p (i+1) - p i ≤ r^i) (N : ℕ) :
    p N - p 0 ≤ 1/(1-r) := by
  have hp : 0 < 1-r := by linarith
  have hi : (p N - p 0)*(1-r) ≤ 1-r^N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      nlinarith only [ih,mul_le_mul_of_nonneg_right (h n) hp.le]
  rw [le_div_iff₀ hp]
  linarith only [hi, pow_nonneg hr N]

#print axioms farthest
#print axioms critical_integral
#print axioms log_gradient
#print axioms passage
#print axioms crossing
#print axioms bad_intervals
#print axioms close_both
#print axioms displacement
end FiveQuestions.Radius
