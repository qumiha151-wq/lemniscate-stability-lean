module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The sign in the two-gap phase law and the transversality tests for
different orders of the two pulses. -/
public noncomputable section
open Real
namespace FiveQuestions.GapPhase

theorem increasing {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < (b*sinh (2*a*x)-a*sin (2*b*x)) / (cosh (2*a*x)-cos (2*b*x)) := by
  have hu : 0 < 2*a*x := by positivity
  have hv : 0 < 2*b*x := by positivity
  apply div_pos
  · have hs := mul_lt_mul_of_pos_left (self_lt_sinh_iff.mpr hu) hb
    have ht := mul_le_mul_of_nonneg_left (sin_le hv.le) ha.le
    linarith only [hs,ht]
  · exact sub_pos.mpr ((show cos (2*b*x) ≤ 1 from cos_le_one _).trans_lt
      (one_lt_cosh.mpr hu.ne'))

theorem phase_fraction (a b s c u v : ℝ) (hs : c^2-s^2=1)
    (hu : u^2+v^2=1) :
    2*(s*u*(a*s*v+b*c*u)-c*v*(a*c*u-b*s*v))
      = b*(2*s*c)-a*(2*v*u) := by
  linear_combination 2*b*s*c*hu - 2*a*u*v*hs

theorem phase_norm (s c u v : ℝ) (hs : c^2-s^2=1)
    (hu : u^2+v^2=1) :
    2*((s*u)^2+(c*v)^2) = c^2+s^2-(u^2-v^2) := by
  linear_combination (v^2-u^2)*hs + (c^2+s^2)*hu

theorem two_values (p q r s x y : ℝ) :
    (s*(p*x+q*y)-q*(r*x+s*y))^2 + (p*(r*x+s*y)-r*(p*x+q*y))^2 =
      (p*s-q*r)^2*(x^2+y^2) := by ring

theorem mixed {p q r s x y : ℝ} (hd : p*s-q*r ≠ 0)
    (ha : p*x+q*y=0) (hb : r*x+s*y=0) : x = 0 ∧ y = 0 := by
  have ht := two_values p q r s x y
  rw [ha,hb] at ht
  have hz : (p*s-q*r)^2*(x^2+y^2) = 0 := by linarith only [ht]
  have hm := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hd)
  constructor <;> nlinarith

theorem mixed_derivative (p q r s a b : ℝ) :
    (-a*p+b*q)*(-a*s-b*r)-(-a*q-b*p)*(-a*r+b*s) =
       (a^2+b^2)*(p*s-q*r) := by ring

theorem balance {u v x y l k : ℝ} (hl : l ≠ 0) (hk : k ≠ 0) :
    k*u+l*x = k*v+l*y ↔ (u-v)/l = (y-x)/k := by
  rw [div_eq_div_iff hl hk]
  constructor <;> intro e <;> linarith

theorem threshold {n x : ℝ} (hn : 0 < n) (hx : x ≤ 1+1/(2*n)) :
    n*(x-1) ≤ 1/2 := by
  have he : n*(1/(2*n))=1/2 := by field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hx hn.le]

#print axioms increasing
#print axioms phase_fraction
#print axioms phase_norm
#print axioms two_values
#print axioms mixed
#print axioms mixed_derivative
#print axioms balance
#print axioms threshold
end FiveQuestions.GapPhase
