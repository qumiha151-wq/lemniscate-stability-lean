module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Comparison with the half-period of a diameter. The change of
variable to a phase interval and the estimates for the rearranged
spatial derivative are assumptions of the scalar comparisons. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.DiameterMass

/-- Truncated stress functionals, expressed as functions of v = 1/S. -/
theorem cut_sign {v g p h δ : ℝ} (hv : 0 ≤ v)
    (hn : v ≤ 2*δ) (hp : p ≤ 0)
    (hg : 8*δ * (-h) ≤ g) (hg₀ : 0 ≤ g) (ha : δ ≤ 1) :
    0 ≤ (g-v*p)/2+v^2*h ∧ 0 ≤ g-2*v*p := by
  have hvp := mul_nonpos_of_nonneg_of_nonpos hv hp
  constructor
  · by_cases hh : 0 ≤ h
    · linarith only [hvp,hg₀,mul_nonneg (sq_nonneg v) hh]
    · have hs : v^2 ≤ 4*δ := by nlinarith
      linarith only [hvp, hg, mul_le_mul_of_nonneg_right hs (neg_nonneg.mpr (le_of_not_ge hh))]
  · linarith only [hvp,hg₀]

/-- The first and second derivatives of H(S) = f(S)/sqrt(S).
    Input r is sqrt(S), a and b are the two derivatives of f. -/
theorem pressure_entropy {r f a b : ℝ} (hr : 0 < r) :
    let h := f/r
    let p := a/r-f/(2*r^3)
    let d := b/r-a/r^3+3*f/(4*r^5)
    r*(h/2+5/2*r^2*p+r^4*d) = r^4*b+3/2*r^2*a ∧
    r^5*(h+2*r^2*p) = 2*r^6*a := by
  dsimp only
  constructor <;> field_simp <;> ring

/-- Substituting f(S) = phi(sqrt(S)), with p and q the two
derivatives of phi, a and b the spatial derivatives of v and angle. -/
theorem root_entropy {v p q a b : ℝ} (hv : 0 < v) :
    let f₁ := p/(2*v)
    let f₂ := q/(4*v^2)-p/(4*v^3)
    (v^4*f₂+3/2*v^2*f₁)*(2*v*a)^2+2*v^6*f₁*b^2 =
      v^4*q*a^2+p*(2*v^3*a^2+v^5*b^2) := by
  dsimp only
  field_simp
  ring

/-- The normalized angular cost, after estimating the negative moment. -/
theorem angular {p b I : ℝ} (hp : 314/100 ≤ p) (hi : 0 < I)
    (hu : I*b^2 ≤ (4/3)^3*(1+3/p)) :
    33/5*b^2 < (25*p^2/8)/I := by
  have hp₀ : 0 < p := by linarith
  have hx : 3/p ≤ (3:ℝ)/(314/100) := by
    rw [div_le_div_iff₀ hp₀ (by norm_num)]
    linarith
  have hy := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 314/100) hp 2
  rw [lt_div_iff₀ hi]
  nlinarith only [hu,hx,hy]

/-- Weak end of the rearranged interval, rescaled by the minimum b.
    Here x = t/b^3, w = b^2 W(t), a = sqrt(b) U'(t), d is the jump
    in R divided by b^(5/2) and z is the deficit divided by b^2. -/
theorem weak_end {x w a d z : ℝ} (hx : 0 < x) (hu : x ≤ 1/2)
    (hw : w ≤ 5/2) (ha : a ≤ 2) (hd : 0 ≤ d)
    (hz : z ≤ 5/2 + 2*a*d + 2*w*x*(1/4+2/5*d)-d^2/x) :
    z ≤ 25/4 := by
  have h₁ : w*x ≤ 5/4 := by
    linarith only [mul_le_mul_of_nonneg_right hw hx.le, hu]
  have h₂ : 2*d^2 ≤ d^2/x := by
    rw [le_div_iff₀ hx]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg d)]
  nlinarith only [hz,h₂,mul_le_mul_of_nonneg_right ha hd,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1/4+2/5*d by linarith),
    sq_nonneg (d-5/4)]

/-- Combining the radial derivative with the angular cost at either
a large or a small minimum. -/
theorem radial_angular {I b p E : ℝ} (hp : 314/100 ≤ p) (hp' : p ≤ 22/7)
    (hi : 0 < I) (hu : I*b^2 ≤ (4/3)^3*(1+3/p)) (he : 0 ≤ E)
    (hs : b < 1/2 → 25*p/48 - E ≤ 25/4*b^2) :
    25*p/48 < E+(25*p^2/8)/I := by
  have h := angular hp hi hu
  by_cases hb : b < 1/2
  · nlinarith only [h,hs hb,sq_nonneg b]
  · have ht : 1/4 ≤ b^2 := by nlinarith
    linarith only [ht,hp',he,h]

/-- The normalized primitive of a diameter in the variable theta. -/
theorem half_profile (A P : ℝ) :
    (∫ t in (0:ℝ)..Real.pi/2,
      A * Real.cos t * (4*P/Real.pi * Real.cos t^2)) = 8*A*P/(3*Real.pi) := by
  let c := A*(4*P/Real.pi)
  let f := fun t : ℝ => c*(Real.sin t - Real.sin t^3/3)
  have hd : ∀ t ∈ uIcc (0:ℝ) (Real.pi/2), HasDerivAt f
      (A * Real.cos t * (4*P/Real.pi * Real.cos t^2)) t := by
    intro t _
    have h := ((Real.hasDerivAt_sin t).sub
      (((Real.hasDerivAt_sin t).pow 3).div_const 3)).const_mul c
    convert h using 1
    all_goals first | rfl | skip
    · dsimp [c]
      nlinarith only [congrArg
        (fun x : ℝ => (A * (4*P/Real.pi) * Real.cos t)*x)
        (Real.sin_sq_add_cos_sq t)]
  have hi : IntervalIntegrable (fun t : ℝ =>
      A * Real.cos t * (4*P/Real.pi * Real.cos t^2)) volume 0 (Real.pi/2) :=
    ((continuous_const.mul Real.continuous_cos).mul
       (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [f,c,Real.sin_zero,Real.sin_pi_div_two]
  ring

#print axioms cut_sign
#print axioms pressure_entropy
#print axioms root_entropy
#print axioms angular
#print axioms weak_end
#print axioms radial_angular
#print axioms half_profile
end FiveQuestions.DiameterMass
