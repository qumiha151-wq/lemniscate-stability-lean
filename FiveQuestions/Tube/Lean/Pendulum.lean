module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! First-order volume control and the cubic coefficient in
the rescaled return near the elliptic branch. -/
public noncomputable section
namespace FiveQuestions.Pendulum

def det (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

/-- If the first two columns have a common small factor t in
their deviations from the identity, the third diagonal entry
has the same accuracy as the volume estimate. -/
theorem volume (a b c d e f g h i t r : ℝ)
    (hd : det (1+a*t) (b*t) c (d*t) (1+e*t) f (g*t) (h*t) i = 1+t*r) :
    i-1 = t*(r - (a+e)*i + f*h + c*g
              - t*(a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g)) := by
  unfold det at hd
  linear_combination hd

theorem shear {D W l p : ℝ} (hd : D ≠ 0) (hl : l ≠ 0)
    (h : l^2 = -D*W) :
    D/l * (W*p) = -l*p := by
  have hw : W = -l^2/D := by
    field_simp
    linarith
  rw [hw]
  field_simp

theorem cubic (z w : ℝ) :
    -(z+w)^3/48 = -(z^3+w^3)/48 - z^2*w/16 - z*w^2/16 := by ring

theorem twist_sign {l c d a b : ℝ} (hl : 0 < l) (hb : b ≠ 0)
    (hc : |c+l/16| ≤ l/64) (hd : |d| ≤ l/64) (ha : |a| ≤ |b|) :
    c-d*a/b < 0 := by
  have r : |a/b| ≤ 1 := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hb)).mpr (by simpa using ha)
  have j : |d*a/b| ≤ l/64 := by
    rw [mul_div_assoc, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg d) r).trans hd
  linarith [(abs_le.mp hc).2,(abs_le.mp j).1]

theorem short_sign {P D B E s ε r : ℝ}
    (hp : 0 < P) (he : 0 < E) (hs : 0 < s) (hε : 0 < ε)
    (hb : B < D)
    (hr : |r| ≤ 2*P*(D-B)/(E^3*s)*ε^3) :
    0 < 4*P*(D-B)/(E^3*s)*ε^3 + r := by
  have h : 0 < 2*P*(D-B)/(E^3*s)*ε^3 := by
    have : 0 < D-B := by linarith
    positivity
  rw [show 4*P*(D-B)/(E^3*s)*ε^3 = 2*(2*P*(D-B)/(E^3*s)*ε^3) by ring]
  linarith [(abs_le.mp hr).1]

#print axioms volume
#print axioms shear
#print axioms cubic
#print axioms twist_sign
#print axioms short_sign
end FiveQuestions.Pendulum
