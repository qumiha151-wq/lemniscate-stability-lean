import CentroidEscape.WeightedExpansion

/-! A rotation-invariant region for the diagonal metric estimate.
    Two vector square completions reduce the estimate to diagonal
    dominance of a two-dimensional quadratic form. -/

noncomputable section
namespace CentroidEscape.MetricStability
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

def metricSquare (h : Fin 7 → ℝ) : ℝ :=
  (h 0)^2+(h 1)^2+(h 2)^2+(h 3)^2+(h 4)^2+(h 5)^2+(h 6)^2

def boxForm (x y u w r : ℝ) (h : Fin 7 → ℝ) : ℝ :=
  (39/20)*metricSquare h -
    (h 0*h 2+h 1*h 3+h 0*h 6
    -(4/5)*w*h 2*h 4+(4/5)*u*h 3*h 4
    +(25/8-(12/25)*r)*h 4*h 5
    +(2/5)*w*h 0*h 5-(2/5)*u*h 1*h 5
    -(2/5)*y*h 2*h 5+(2/5)*x*h 3*h 5)

namespace Disk
variable (z r g h : ℝ)

def mixed := 613/200-12*r/25+4*z/45
def last := 92159/54000+z/81
def remnant := 867/500*g^2+last z*h^2-mixed z r*g*h

theorem nonneg (hz : |z|≤9/2) (lo : 0≤r) (hi : r≤49/4) :
    0 ≤ remnant z r g h := by
  obtain ⟨l,u⟩ := abs_le.mp hz
  have a : |mixed z r|/2 ≤ 867/500 := by
    unfold mixed
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith
  have b : |mixed z r|/2 ≤ last z := by
    unfold mixed last
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith
  have k : 2*|g*h| ≤ g^2+h^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|g|-|h|),sq_abs g,sq_abs h]
  have q := le_abs_self (mixed z r * (g*h))
  rw [abs_mul] at q
  unfold remnant
  linarith only [q,mul_le_mul_of_nonneg_left k (abs_nonneg (mixed z r)),
    mul_le_mul_of_nonneg_right a (sq_nonneg g),mul_le_mul_of_nonneg_right b (sq_nonneg h)]

theorem paired {x y u w : ℝ} (a : x^2+y^2 ≤ 25/3) (b : u^2+w^2 ≤ 243/100) :
    |x*u+y*w| ≤ 9/2 := by
  have e := mul_le_mul a b (by positivity) (by norm_num)
  have c : (x*u+y*w)^2+(x*w-y*u)^2=(x^2+y^2)*(u^2+w^2) := by ring
  nlinarith only [e,c,sq_nonneg (x*w-y*u),sq_abs (x*u+y*w),abs_nonneg (x*u+y*w)]

def square (a t U X g h : ℝ) :=
  9/5*(a-5/18*(t-2/5*h*U))^2 + t^2/90 +
    9/5*(t-5/18*((4/5*g-h/9)*U+2/5*h*X))^2

theorem squares (a t U X g h : ℝ) : 0 ≤ square a t U X g h := by
  unfold square
  positivity

theorem split (x y u w r : ℝ) (d : Fin 7 → ℝ) :
    boxForm x y u w r d =
    3/20*(d 0-10/3*d 6)^2 + 3/20*(d 1)^2 + 17/60*(d 6)^2 +
    square (d 0) (d 2) (-w) (-y) (d 4) (d 5) +
    square (d 1) (d 3) u x (d 4) (d 5) +
    5/36*((243/100-(u^2+w^2))*(4/25*(d 5)^2+(4/5*d 4-d 5/9)^2)+
          (25/3-(x^2+y^2))*(4/25*(d 5)^2)) +
    remnant (x*u+y*w) r (d 4) (d 5) := by
  unfold boxForm metricSquare square remnant mixed last
  ring

theorem region {x y u w r : ℝ} (a : x^2+y^2≤25/3) (b : u^2+w^2≤243/100)
    (lo : 0≤r) (hi : r≤49/4) (d : Fin 7 → ℝ) :
    0 ≤ boxForm x y u w r d := by
  rw [split]
  have e := sub_nonneg.mpr a
  have f := sub_nonneg.mpr b
  have m := squares (d 0) (d 2) (-w) (-y) (d 4) (d 5)
  have n := squares (d 1) (d 3) u x (d 4) (d 5)
  have q := nonneg _ _ (d 4) (d 5) (paired a b) lo hi
  positivity

theorem original {x y u w r : ℝ}
    (hx : |x|≤8/5) (hy : |y|≤12/5) (hu : |u|≤11/10) (hw : |w|≤11/10)
    (hr0 : 0≤r) (hr1 : r≤49/4) (h : Fin 7 → ℝ) : 0≤boxForm x y u w r h := by
  apply region _ _ hr0 hr1
  · nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  · nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hw).1,(abs_le.mp hw).2]
end Disk

end CentroidEscape.MetricStability
#print axioms CentroidEscape.MetricStability.Disk.region
#print axioms CentroidEscape.MetricStability.Disk.original
