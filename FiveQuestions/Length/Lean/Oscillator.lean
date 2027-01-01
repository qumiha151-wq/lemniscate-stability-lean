module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Weighted comparison for the limiting oscillator. The main identity
    is a spatial flux, with no time derivative of the phase assumed. -/
public noncomputable section
open Set
namespace FiveQuestions.Oscillator

/-- The local weak production minus the claimed integrand is the
derivative of 2*r^2*⟨Y,V⟩*Φ'. Here v = ⟨Y,V⟩, w = ⟨Y,U⟩,
d = ⟨Y,V_a⟩, u = |U|² and b = K_a. -/
theorem weighted_flux {r a b v w d u n f g h : ℝ}
    (hk : r*b = r*a+2*v) (hu : w+u = r*d+r*a^2/4+r^3*n) :
    let B := 2*r - 3*r*a^2/2 - 2*r^3*n
    B*(f+r*g)-r^2*a*(g*b+a*g+r*h*b)+2*r*g*w
    - (B*f-3*r^2*a*g*b-r^3*h*b^2-2*r*g*u)
    = (4*r*a*v+2*r^2*(1+d))*g+2*r^2*v*h*b := by
  intro B
  dsimp only [B]
  rw [show v = (r*b-r*a)/2 by linarith only [hk],
      show w = r*d+r*a^2/4+r^3*n-u by linarith only [hu]]
  ring

theorem weighted_absorption {r a f b n u : ℝ}
    (hr : 0 ≤ r) (hf : 4 ≤ f) (hn : 0 ≤ n) (hu : 0 ≤ u) :
    (2*r-3*r*a^2/2-2*r^3*n)*f-3*r^2*a*b-r^3*b^2-2*r*u
    ≤ 2*r*f-(r^3*b^2+r*u)/2 := by
  have ht : 0 ≤ 3*r*a^2/2+2*r^3*n := by positivity
  linarith only [mul_le_mul_of_nonneg_right hf ht, mul_nonneg hr (sq_nonneg (r*b+3*a)),
    mul_nonneg hr (sq_nonneg a), mul_nonneg hr hu, show 0 ≤ r^3*n by positivity]

/-- The two nearby ages, tested at a later time with ratio at least six. -/
theorem tilt {l z w : ℝ} (hw : 0 < w) (ha : w ≤ 1/20)
    (hl : l = 1-w) (hz : 0 < z) (hs : 6*l^2*z^2 ≤ 5*l^2+1) :
    1-5*w/4 ≤ l/z := by
  subst l
  rw [le_div_iff₀ hz]
  have hc : 0 < 1-w := by linarith
  have hd : z ≤ 1+w/4 := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by linarith : 0 ≤ 1+w/4) hh
    have h₁ : 0 < 8-37*w+18*w^2+3*w^3 := by
      linarith only [ha,sq_nonneg w,pow_nonneg hw.le 3]
    linarith only [hs, mul_pos hw h₁,
      mul_lt_mul_of_pos_left hh' (pow_pos hc 2)]
  nlinarith [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1-5*w/4)]

theorem contact {r q m w : ℝ} (hm : 0 < m) (hw : 0 < w)
    (ha : w ≤ 1/40) (hb : w ≤ m/64) (hq : 0 ≤ q)
    (h : r+q ≤ m+w^2)
    (h' : (1-5*w/4)*m-w^2 ≤ r+(1-w)^2*q) :
    m/4 ≤ r ∧ m+2*w^2-(r+q) ≤ (1+2*m)*w := by
  have h₁ : (2-w)*q ≤ 5*m/4+2*w := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [h,h']
  have h₂ : q ≤ 2*m/3 := by
    linarith only [h₁,hb,hm,mul_le_mul_of_nonneg_right ha hq]
  have h₃ : (1-5*w/4)*m-w^2 ≤ r+q := by
    have h₄ : (1-w)^2 ≤ 1 := by nlinarith
    linarith only [h',mul_le_mul_of_nonneg_right h₄ hq]
  constructor
  · linarith only [h₂,h₃,mul_le_mul_of_nonneg_right ha hm.le,
        mul_le_mul_of_nonneg_right hb hw.le,hm]
  · nlinarith only [h₃,mul_le_mul_of_nonneg_right ha hw.le,hw,mul_pos hm hw]

theorem flat_window {F : ℕ → ℝ} {n : ℕ} {b : ℝ}
    (hn : 0 < n) (h : F 0 - F n ≤ n*b) :
    ∃ i < n, F i - F (i+1) ≤ b := by
  by_contra! hb
  have ht : ∀ k ≤ n, F 0 - F k ≥ k*b := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hh := hb k hk
      have hi := ih (Nat.le_of_succ_le hk)
      push_cast
      linarith
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ m =>
    have hi := ht m (Nat.le_succ _)
    have hj := hb m (Nat.lt_succ_self m)
    push_cast at h
    linarith

/-- A scalar coordinate of the limiting trajectory on a convex interval. -/
theorem harmonic {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0:ℝ) ∈ I)
    {Y V : ℝ → ℝ} (hy : ∀ t ∈ I, HasDerivAt Y (V t) t)
    (hv : ∀ t ∈ I, HasDerivAt V (-Y t) t) (t : ℝ) (ht : t ∈ I) :
    Y t = Y 0 * Real.cos t + V 0 * Real.sin t ∧
    V t = V 0 * Real.cos t - Y 0 * Real.sin t := by
  have hc : ∀ g : ℝ → ℝ, (∀ x ∈ I, HasDerivAt g 0 x) → g t = g 0 := by
    intro g hd
    have h := hI.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hd x hx).differentiableAt)
      (C := 0) (fun x hx => by rw [(hd x hx).deriv, norm_zero]) h0 ht
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h
  have h₁ := hc (fun x => Y x*Real.cos x - V x*Real.sin x) (by
    intro x hx
    convert ((hy x hx).mul (Real.hasDerivAt_cos x)).sub
        ((hv x hx).mul (Real.hasDerivAt_sin x)) using 1
    <;> first | rfl | ring)
  have h₂ := hc (fun x => V x*Real.cos x + Y x*Real.sin x) (by
    intro x hx
    convert ((hv x hx).mul (Real.hasDerivAt_cos x)).add
        ((hy x hx).mul (Real.hasDerivAt_sin x)) using 1
    <;> first | rfl | ring)
  simp only [Real.sin_zero,Real.cos_zero,mul_one,mul_zero,sub_zero,add_zero] at h₁ h₂
  rw [← h₁,← h₂]
  constructor
  · linarith only [congrArg (fun x : ℝ => Y t*x) (Real.sin_sq_add_cos_sq t)]
  · linarith only [congrArg (fun x : ℝ => V t*x) (Real.sin_sq_add_cos_sq t)]

#print axioms weighted_flux
#print axioms weighted_absorption
#print axioms tilt
#print axioms contact
#print axioms flat_window
#print axioms harmonic
end FiveQuestions.Oscillator
