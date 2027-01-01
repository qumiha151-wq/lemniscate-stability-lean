module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Spatial stress comparison. All variables in the local expansion
    are in the orthonormal frame of the limiting stress. -/
public noncomputable section
open scoped RealInnerProductSpace
namespace FiveQuestions.Pressure

/-- The motion and the energy loss leave one spatial velocity.
    r = sqrt(S), a = S_a, b is the derivative of the direction angle,
    f and g are the components of grad h. w is the derivative of S-h. -/
theorem production (r a b f g p d e w : ℝ) :
    - (r^2*d+p/2)*(a^2/2+r^4*b^2)
    - (r^2*d-p/2)*(a^2/2+r^4*b^2)
    - r^2*a*(r^2*e*w+d*a/2) - r*a*d*f/2
    + d*(r*a*f+r^3*b*g) =
    - e*r^4*a*w - d*(3/2*r^2*a^2 + 2*r^6*b^2 - (r*a*f/2+r^3*b*g)) := by
  ring

/-- After integration by parts. The Hessian term u is h_{ξξ}. -/
theorem divergence {r a b f g d e w u : ℝ} (hw : r*w = r*a-f) :
    -e*r^4*w^2 - d*(3/2*r^2*a^2 + 2*r^6*b^2 - (r*a*f/2+r^3*b*g))
    + d*(r^2*u + 3/2*r*a*f+r^3*b*g)
    = d*(r^2*u+2*(r*a*f/2+r^3*b*g)-2*((r*a/2)^2+(r^3*b)^2))
        - (e*r^4*w^2+d*r^2*w*a) := by
  rw [show f = r*a-r*w by linarith]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spatial_square (u v : E) :
    2*⟪v,u⟫ - 2*‖u‖^2 ≤ ‖v‖^2/2 := by
  have h := sq_nonneg ‖v - (2:ℝ) • u‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  nlinarith only [h]

theorem supersolution {c ht h S u : ℝ} {v : E}
    (hc : 0 ≤ c) (hp : c*‖v‖^2/2+c*h*u ≤ ht) (U : E) :
    -ht+c*S*u+2*c*⟪v,U⟫-2*c*‖U‖^2 ≤ c*(S-h)*u := by
  linarith only [hp, mul_le_mul_of_nonneg_left (spatial_square U v) hc]

/-- The error is proportional to the positive-part test itself. -/
theorem absorb {r d e n p w f : ℝ} (hr : 0 < r)
    (he : 0 < e) (hd : 0 ≤ d) (hn : 1 < n)
    (hp : (n-1)*d^2=n*e*p) :
    -(e*r^4*w^2+d*r^2*w^2+d*r*w*f) ≤ n*p*f^2/(4*(n-1)*r^2) := by
  have h : 0 < n-1 := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ he
  linarith only [congrArg (fun x : ℝ => x*f^2) hp,
    mul_nonneg h.le (sq_nonneg (2*e*r^3*w+d*f)),
    show 0 ≤ 4*e*(n-1)*d*r^4*w^2 by positivity]

/-- Differentiating the regularisation on its entire positive branch. -/
theorem clip_equation {ψ : ℝ → ℝ} {x l : ℝ} (ha : 0 < ψ x)
    (hl : ∀ y, deriv ψ y = 1 - l/Real.sqrt (ψ y))
    (hd : DifferentiableAt ℝ ψ x) :
    ψ x * deriv (deriv ψ) x = deriv ψ x * (1-deriv ψ x)/2 := by
  have hr := Real.sqrt_pos.mpr ha
  have h := HasDerivAt.const_sub (1:ℝ)
    ((hasDerivAt_const x l).fun_div (hd.hasDerivAt.sqrt ha.ne') hr.ne')
  have he : deriv ψ = fun y => 1 - l/Real.sqrt (ψ y) := funext hl
  rw [he,h.deriv,hl]
  nth_rw 1 [← Real.sq_sqrt ha.le]
  field_simp
  ring

theorem clip_supersolution {d f g t c r u v : ℝ}
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (he : f*g = d*(1-d)/2) (ht : c*r/2+c*f*u ≤ t) (hv : v ≤ r) :
    c*d^2*r/2+c*f*(g*v+d*u) ≤ d*t := by
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ c*f*g by positivity),
    congrArg (fun x : ℝ => c*x*r) he, mul_le_mul_of_nonneg_left ht hd]

/-- Exact sign of the Hessian term for a quadratic with centre O. -/
theorem quadratic (c a b r : ℝ) :
    c*(4*a^2*r)/2+c*(a*r+b)*(2*a) = 4*c*a^2*r + 2*c*a*b := by
  ring

theorem retreat {c a b r z : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hz : z ≤ a*r+b) :
    c*(4*a^2*r)/2+c*z*(2*a) ≤ 4*c*a^2*r + 2*c*a*b := by
  rw [← quadratic]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz hc) (by positivity))

/-- Optimise over the comparison quadratics, including the edge r = H.
    For 2*r > H we test with q = σ/(2*r). -/
theorem hole {H r σ : ℝ} (hr : 0 ≤ r) (hs : r ≤ H) (hz : 0 ≤ σ)
    (h : ∀ q : ℝ, 0 < q → q ≤ 1 → σ*q ≤ H-r+r*q^2) :
    σ^2 + (max (2*r-H) 0)^2 ≤ H^2 := by
  have hi : σ ≤ H := by linarith [h 1 zero_lt_one le_rfl]
  rcases le_total (2*r) H with ht|ht
  · rw [max_eq_right (by linarith : 2*r-H ≤ 0)]
    nlinarith
  rw [max_eq_left (by linarith : 0 ≤ 2*r-H)]
  have hk := mul_le_mul_of_nonneg_left hs hr
  rcases hz.eq_or_lt with he|he
  · nlinarith
  have hp : 0 < 2*r := lt_of_lt_of_le he (hi.trans ht)
  have hw := h (σ/(2*r)) (div_pos he hp) ((div_le_iff₀ hp).mpr (by linarith))
  have hr' : 0 < r := by linarith
  field_simp at hw
  nlinarith only [hw]

#print axioms production
#print axioms divergence
#print axioms spatial_square
#print axioms supersolution
#print axioms absorb
#print axioms clip_equation
#print axioms clip_supersolution
#print axioms quadratic
#print axioms retreat
#print axioms hole
end FiveQuestions.Pressure
