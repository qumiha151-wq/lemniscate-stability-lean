module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Testing diameter laws by functions and positive moments. The
compactness of the geometric sequence and its approximation by
oscillator paths are not assumed as Lean declarations. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.DiameterLaw

/-- A single chord determines its two endpoints on arbitrary C1
tests. The input f is the restriction of the planar test to the line. -/
theorem invert {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x)
    (hc : Continuous d) :
    (∫ x in (-1:ℝ)..1, f x+x*d x)/2 = (f 1+f (-1))/2 := by
  have hp : ∀ x ∈ uIcc (-1:ℝ) 1,
      HasDerivAt (fun t => t*f t) (f x+x*d x) x := by
    intro x _
    have hx := (hasDerivAt_id' x).mul (h x)
    rw [one_mul] at hx
    exact hx
  have hf : Continuous f := continuous_iff_continuousAt.2
    fun x => (h x).continuousAt
  have hi : IntervalIntegrable (fun x => f x+x*d x) volume (-1) 1 :=
    (hf.add (continuous_id'.mul hc)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi]
  ring

/-- Uniform sampling along a diameter. -/
theorem second_moment (a : ℝ) :
    (∫ x in (-1:ℝ)..1, (1-x^2)*a^2)/2 = 2/3*a^2 := by
  let F := fun t : ℝ => (t-t^3/3)*a^2
  have hp : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt F ((1-t^2)*a^2) t := by
    intro t _
    have h := ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 3)).mul_const (a^2)
    convert h using 1 <;> first | rfl | norm_num
  have hi : IntervalIntegrable (fun x : ℝ => (1-x^2)*a^2) volume (-1) 1 :=
    ((continuous_const.sub (continuous_id'.pow 2)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi]
  dsimp only [F]
  ring

/-- The phase weight in the variable theta, x = sin theta. -/
theorem first_moment (a : ℝ) :
    (∫ t in -(Real.pi/2)..(Real.pi/2), a*Real.cos t^2)/2 = Real.pi/4*a := by
  let F := fun t : ℝ => a/2 * (t+Real.sin t * Real.cos t)
  have hp : ∀ t ∈ uIcc (-(Real.pi/2)) (Real.pi/2),
      HasDerivAt F (a*Real.cos t^2) t := by
    intro t _
    have h := ((hasDerivAt_id' t).add
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).const_mul (a/2)
    convert h using 1
    <;> first | rfl | nlinarith only [congrArg (fun x : ℝ => a*x) (Real.sin_sq_add_cos_sq t)]
  have hi : IntervalIntegrable (fun t => a*Real.cos t^2)
      volume (-(Real.pi/2)) (Real.pi/2) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi]
  simp only [F,Real.cos_neg,Real.cos_pi_div_two]
  ring

/-- Variance of the radius under an arbitrary probability measure.
    An atom at zero is allowed. -/
theorem variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a : Ω → ℝ}
    (hi : Integrable a μ) (hi₂ : Integrable (fun x => (a x)^2) μ) :
    (∫ x, a x ∂μ)^2 ≤ ∫ x, (a x)^2 ∂μ := by
  let m := ∫ x, a x ∂μ
  have hb : Integrable (fun x => a x^2 - 2*m*a x) μ := hi₂.sub (hi.const_mul (2*m))
  have hc : Integrable (fun _ : Ω => m^2) μ := integrable_const _
  have hx : 0 ≤ (∫ x, a x^2 - 2*m*a x + m^2 ∂μ) := by
    apply integral_nonneg
    intro x
    change 0 ≤ a x^2 - 2*m*a x + m^2
    nlinarith only [sq_nonneg (a x-m)]
  rw [integral_add hb hc,
      integral_sub hi₂ (hi.const_mul (2*m)),integral_const_mul, integral_const] at hx
  simp only [probReal_univ, one_smul] at hx
  unfold m at hx
  linarith only [hx]

theorem sharp_moments {p M m a b : ℝ} (hp : 0 < p) (hm : 0 < m)
    (h₁ : m=p/4*a) (h₂ : M=2/3*b) (hv : a^2 ≤ b) :
    32/(3*p^2) ≤ M/m^2 ∧
       (32/(3*p^2) = M/m^2 ↔ a^2=b) := by
  rw [le_div_iff₀ (by positivity),eq_div_iff (by positivity : m^2 ≠ 0)]
  rw [h₁,h₂]
  field_simp
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

theorem all_finite {p K : ℝ} (hp : 0 < p) (hk : 32/(3*p^2) ≤ K) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (32/(3*p^2))*a/a^2 = K := by
  have hp₁ : 0 < 32/(3*p^2) := by positivity
  have hk₁ : 0 < K := hp₁.trans_le hk
  refine ⟨(32/(3*p^2))/K,by positivity,(div_le_one hk₁).mpr hk,?_⟩
  field_simp

/-- After subtracting the constant in the curvature equation, a short
window suppresses all three derivatives if four zeros occur. -/
theorem four_zeros {u d k h y : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hy : 0 ≤ y)
    (h₁ : u ≤ h^3*d) (h₂ : k ≤ h^2*d)
    (h₃ : d ≤ 3*y*k+2*u*y) (hs : 3*y*h^2+2*h^3*y < 1) :
    d = 0 ∧ k = 0 ∧ u = 0 := by
  have hd₀ : d = 0 := by
    by_contra h
    have hpos := hd.lt_of_ne (Ne.symm h)
    nlinarith only [h₃, mul_le_mul_of_nonneg_left h₁ hy,
      mul_le_mul_of_nonneg_left h₂ hy,mul_lt_mul_of_pos_right hs hpos]
  rw [hd₀] at h₁ h₂
  exact ⟨hd₀,by linarith,by linarith⟩

#print axioms invert
#print axioms second_moment
#print axioms first_moment
#print axioms variance
#print axioms sharp_moments
#print axioms all_finite
#print axioms four_zeros
end FiveQuestions.DiameterLaw
