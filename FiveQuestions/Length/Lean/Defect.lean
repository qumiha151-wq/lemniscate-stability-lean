module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! A signed angular increment on an interval with two moving endpoints.
The final two estimates start from the scalar differential inequality. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.Defect

/-- The two material Jacobians and the distance between the endpoints. -/
theorem pair {X Y r j χ ψ : ℝ → ℝ} {t v w p q R k h : ℝ}
    (hx : HasDerivAt X v t) (hy : HasDerivAt Y w t) (ha : X t = 1) (hb : Y t = 1)
    (hr : HasDerivAt r R t) (hj : HasDerivAt j (p-q) t)
    (hc : HasDerivAt χ k (r t)) (hp : HasDerivAt ψ h (j t)) :
    HasDerivAt (fun a => X a * Y a * χ (r a) * ψ (j a))
      ((χ (r t)*(v+w)+k*R)*ψ (j t)+χ (r t)*h*(p-q)) t := by
  convert ((hx.mul hy).mul (hc.comp t hr)).mul (hp.comp t hj) using 1
  <;> first | rfl | (simp only [Pi.mul_apply,Function.comp_apply,ha,hb]; ring)

/-- Integrate the coefficient of the strain at one input point.
G is the angular increment integrated over all left endpoints, G' the
sum of the increments immediately to the left and to the right. -/
theorem linear_zero {χ χ' G left right : ℝ → ℝ} {a b σ : ℝ}
    (hχ : ∀ x, HasDerivAt χ (χ' x) x)
    (hg : ∀ x, HasDerivAt G (left x + right x) x)
    (ha : χ a = 0) (hb : χ b = 0)
    (hi : IntervalIntegrable (fun x =>
      χ x * (σ*left x + σ*right x) + χ' x * (σ*G x)) volume a b) :
    (∫ x in a..b, χ x * (σ*left x + σ*right x) + χ' x * (σ*G x)) = 0 := by
  have hd (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (fun t => χ t * (σ*G t))
        (χ x * (σ*left x + σ*right x) + χ' x * (σ*G x)) x := by
    convert (hχ x).mul ((hg x).const_mul σ) using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, ha,hb]
  ring

theorem good_window (f u : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    f^2-u*f-u^2+1 =
      (f-(u+s)/2)^2+(s*u-1)^2*(s*u+3/4)+s*(f-u^3) := by
  rcases hs with h|h <;> rw [h] <;> ring

theorem pressure {u p : ℝ → ℝ} {x f : ℝ}
    (hu : HasDerivAt u (p x) x)
    (hp : HasDerivAt p ((f-u x^3)/2) x) :
    HasDerivAt (fun y => 2*u y*p y)
      ((u x^4+4*p x^2-3*u x^4)/2+u x*f) x := by
  convert (hu.const_mul 2).mul hp using 1 <;> first | rfl | ring

theorem absorb {d h b c A M B : ℝ}
    (hc : 0 ≤ c) (hA : A ≤ d)
    (hH : h + 4*c*d ≤ M) (hb : |b| ≤ c*d+B) :
    h-2*b+c*(A+d) ≤ M+2*B := by
  nlinarith only [hH, (abs_le.mp hb).1, mul_le_mul_of_nonneg_left hA hc]

/-- Work with an affine integrating factor. No bound on the instantaneous
number of bad windows is required. -/
theorem unit {A F D M : ℝ → ℝ} {a c : ℝ}
    (hc : 0 < c)
    (h : ∀ x ∈ Icc a (a+1), 0 ≤ A x ∧ 0 ≤ D x ∧ 0 ≤ M x ∧
      HasDerivAt A (F x) x ∧ F x + c*(A x+D x) ≤ M x)
    (hi : IntervalIntegrable (fun x => (1+c*(x-a))*F x+c*A x) volume a (a+1))
    (hd : IntervalIntegrable D volume a (a+1))
    (hm : IntervalIntegrable M volume a (a+1)) :
    (1+c)*A (a+1)+c*(∫ x in a..a+1, D x) ≤
      A a+(1+c)*(∫ x in a..a+1, M x) := by
  have ht : a ≤ a+1 := by linarith
  have hp (x : ℝ) (hx : x ∈ uIcc a (a+1)) :
      HasDerivAt (fun y => (1+c*(y-a))*A y)
        ((1+c*(x-a))*F x+c*A x) x := by
    rw [uIcc_of_le ht] at hx
    have hq := (((hasDerivAt_id' x).sub_const a).const_mul c).const_add 1
    convert hq.mul (h x hx).2.2.2.1 using 1 <;> first | rfl | ring
  have hq := intervalIntegral.integral_mono_on ht
    (hi.add (hd.const_mul c)) (hm.const_mul (1+c)) (by
      intro x hx
      obtain ⟨ha,hxD,hxM,_,hf⟩ := h x hx
      have hh : 0 ≤ c*(x-a) := mul_nonneg hc.le (sub_nonneg.mpr hx.1)
      have hs : c*(x-a) ≤ c := by nlinarith [hx.2]
      linarith only [mul_le_mul_of_nonneg_left hf (add_nonneg zero_le_one hh),
         mul_le_mul_of_nonneg_right hs hxM, mul_nonneg hh (mul_nonneg hc.le ha),
         mul_nonneg hh (mul_nonneg hc.le hxD)])
  rw [intervalIntegral.integral_add hi (hd.const_mul c),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hq
  linarith only [hq]

theorem iterate {A : ℕ → ℝ} {c B : ℝ}
    (hc : 0 < c)
    (h : ∀ n, (1+c)*A (n+1) ≤ A n+B) (n : ℕ) :
    A n ≤ max (A 0) (B/c) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have he : B ≤ max (A 0) (B/c) * c := (div_le_iff₀ hc).mp (le_max_right _ _)
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    linarith only [he,h n,ih]

#print axioms pair
#print axioms linear_zero
#print axioms good_window
#print axioms pressure
#print axioms absorb
#print axioms unit
#print axioms iterate
end FiveQuestions.Defect
