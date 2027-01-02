module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Local calculus of the stress integral. All velocities are in
the purely normal gauge. The scale-averaging argument is in Charge.zh.md. -/
public noncomputable section
namespace FiveQuestions.Charge

def quad (k p F G H : ℝ) : ℝ := p^2*F^2+k*p*F*G-k^2/2*F*H

theorem stress {k p : ℝ → ℝ} {s F : ℝ}
    (hk : HasDerivAt k (p s) s) (hp : HasDerivAt p (F-k s^3/2) s) :
    HasDerivAt (fun x => (k x^2/2)^2+p x^2) (2*p s*F) s := by
  convert (((hk.pow 2).div_const 2).pow 2).add (hp.pow 2) using 1
  <;> first | rfl | (norm_num [Pi.pow_apply]; ring)

/-- Eliminate the mixed derivative of the density by its Euler identity. -/
theorem euler (k p F a g hk hpk hpp : ℝ)
    (h : hk-p*hpk = k*a - k*(k^2/2)^2*g)
    (h₂ : hpp = k^2/2*g) :
    hk-(hpk*p+hpp*(F-k^3/2)) = k*a-k^2/2*g*F := by
  rw [h₂]
  linarith only [h]

theorem transport (k p F kt kts h hk hp hps a g : ℝ)
    (h₁ : h-p*hp = k^2/2*a)
    (h₂ : hk-hps = k*a-k^2/2*g*F) :
    hk*kt+hp*(kts-k*F*p)+k*F*h-(hps*kt+hp*kts)
    = (k*a-k^2/2*g*F)*kt+k^3/2*F*a := by
  linear_combination k*F*h₁ + kt*h₂

theorem flux {a k p f v : ℝ → ℝ} {s g H : ℝ}
    (hk : HasDerivAt k (p s) s) (hp : HasDerivAt p (f s-k s^3/2) s)
    (hf : HasDerivAt f (v s) s) (hv : HasDerivAt v H s)
    (ha : HasDerivAt a (-g*p s*f s) s) :
    HasDerivAt (fun x => a x*(p x*f x-k x*v x))
      ((-g*p s*f s)*(p s*f s-k s*v s)+
        a s*((f s-k s^3/2)*f s-k s*H)) s := by
  convert ha.mul ((hp.mul hf).sub (hk.mul hv)) using 1
  <;> first | rfl | (simp only [Pi.mul_apply, Pi.sub_apply]; ring)

theorem balance (k p F G H a g : ℝ) :
    (k*a-k^2/2*g*F)*(-H-k^2*F)+k^3/2*F*a
      -((-g*p*F)*(p*F-k*G)+a*((F-k^3/2)*F-k*H))
    = -(a-2*((k^2/2)^2+p^2)*g)*F^2-g*quad k p F G H := by
  unfold quad
  ring

/-- Local identity after the two integrations by parts in (12).
Z denotes the inverse of R^2 + μ^4. -/
theorem square (k p f v a g Z : ℝ) :
    (a-((k^2/2)^2*2+p^2)*g)*f^2+k^2/2*g*v^2+
      (2*k*p*g-5/2*(k^2/2)*g*p*f*Z)*f*v
      -3/4*g*((p^2-k^4/2+k*f-5/2*k*p^2*f*Z)*f^2+2*k*p*f*v)
    = g/2*(k*v+p/2*(1-5/2*(k*f*Z))*f)^2+
      (a-g*(15/8*((k^2/2)^2+p^2)-11/8*(k^2/2)^2+3/4*k*f
           -5/2*p^2*(k*f*Z)+25/32*p^2*(k*f*Z)^2))*f^2 := by ring

def H (B l x : ℝ) : ℝ :=
    15/8-11/8*(1-B)+3/4*x-5/2*B*l*x+25/32*B*l^2*x^2

theorem left_bound {B l : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    H B l (-1/16) ≤ 2 := by
  unfold H
  have h₁ : B*l ≤ 1 := by nlinarith
  have h₂ : B*l^2 ≤ 1 := by
    rw [sq, ← mul_assoc]
    exact mul_le_one₀ h₁ hl hl'
  linarith only [hb',h₁,h₂]

theorem right_bound {B l : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    H B l 2 ≤ 2+11/8*(1-l) := by
  unfold H
  have h : B*l^2 ≤ B*l :=
    mul_le_mul_of_nonneg_left (by nlinarith) hb
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hl'),
    mul_nonneg hb hl]

theorem chord {B l x : ℝ} (hb : 0 ≤ B)
    (hx : -1/16 ≤ x) (hx' : x ≤ 2) :
    33*H B l x ≤ (32-16*x)*H B l (-1/16)+(1+16*x)*H B l 2 := by
  unfold H
  nlinarith only [mul_nonneg (mul_nonneg hb (sq_nonneg l))
     (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))]

theorem retained {B l x : ℝ} (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hx : -1/16 ≤ x) (hx' : x ≤ 2) :
    5/16*(1-l) ≤ 1-l/2*H B l x := by
  have h₀ : H B l (-1/16) ≤ 2+11/8*(1-l) :=
    (left_bound hb hb' hl hl').trans (by linarith)
  have h₁ := right_bound hb hb' hl hl'
  have h : H B l x ≤ 2+11/8*(1-l) := by
    linarith only [chord (l:=l) hb hx hx',
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 32-16*x by linarith),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+16*x by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left h hl, sq_nonneg (1-l)]

theorem open_coefficient {a z c J G P : ℝ}
    (h : -(a*c*z)/2 = -J/2+(G-P)) :
    J = a*c*z+2*(G-P) := by linarith

/-- Once the endpoint mass is subtracted, a positive contribution to
the running maximum must come from bounded logarithmic time. -/
theorem bounded_gain {s t a b d J U K C : ℝ}
    (ht : 0 ≤ t) (hd : b+d ≤ a)
    (h₀ : a*s-C ≤ J) (h₁ : U ≤ a*(s-t)+b*t+C) (h₂ : K ≤ d*t+C) :
    U+K-J ≤ 3*C := by
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right hd ht]

#print axioms stress
#print axioms euler
#print axioms transport
#print axioms flux
#print axioms balance
#print axioms square
#print axioms left_bound
#print axioms right_bound
#print axioms chord
#print axioms retained
#print axioms open_coefficient
#print axioms bounded_gain
end FiveQuestions.Charge
