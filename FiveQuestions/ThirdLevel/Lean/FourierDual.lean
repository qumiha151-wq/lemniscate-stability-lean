import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar steps in the three-frequency proof. The Fourier bounds and the
finite rational box check are inputs, not consequences of this file.
-/

noncomputable section
namespace FiveQuestions.ThirdLevel

def test (p q x y R D t : ℝ) : ℝ :=
  p + q*t - |x + y*t| - R * (t^2 / (1-D*t))

theorem perspective {a b l₁ μ D : ℝ} (hl : 0 ≤ l₁) (hm : 0 ≤ μ)
    (hs : l₁ + μ = 1) (ha : 0 < 1-D*a) (hb : 0 < 1-D*b) :
    (l₁*a+μ*b)^2 / (1-D*(l₁*a+μ*b)) ≤
      l₁*(a^2/(1-D*a)) + μ*(b^2/(1-D*b)) := by
  let A := 1-D*a
  let B := 1-D*b
  have he : 1-D*(l₁*a+μ*b) = l₁*A+μ*B := by
    dsimp [A,B]
    linarith
  have hp : 0 < l₁*A+μ*B := by
    have hA : 0 < A := ha
    have hB : 0 < B := hb
    rcases hl.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) hB
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg hm hB.le)
  rw [he, div_le_iff₀ hp]
  have ht : 0 < A*B := mul_pos ha hb
  apply le_of_mul_le_mul_left _ ht
  change A*B * (l₁*a+μ*b)^2 ≤ A*B * ((l₁*(a^2/A) + μ*(b^2/B)) * (l₁*A+μ*B))
  have hA : A ≠ 0 := ne_of_gt ha
  have hB : B ≠ 0 := ne_of_gt hb
  have hr : A*B * ((l₁*(a^2/A) + μ*(b^2/B)) * (l₁*A+μ*B)) =
      A*B * (l₁*a+μ*b)^2 + l₁*μ*(a*B-b*A)^2 := by
    field_simp
    ring
  rw [hr]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl hm) (sq_nonneg _))

theorem endpoints {p q x y R D a b t δ : ℝ}
    (hab : a < b) (hlt : a ≤ t) (hrt : t ≤ b)
    (ha : 0 < 1-D*a) (hb : 0 < 1-D*b) (hR : 0 ≤ R)
    (left : δ < test p q x y R D a) (right : δ < test p q x y R D b) :
    δ < test p q x y R D t := by
  let l := (b-t)/(b-a)
  let m := (t-a)/(b-a)
  have hp := sub_pos.mpr hab
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hrt) hp.le
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hlt) hp.le
  have hs : l+m=1 := by dsimp [l,m]; rw [← add_div]; field_simp; ring
  have he : l*a+m*b=t := by dsimp [l,m]; field_simp; ring
  have h := perspective hl hm hs ha hb
  rw [he] at h
  have ht : |x+y*t| ≤ l*|x+y*a|+m*|x+y*b| := by
    have hf : x+y*t=l*(x+y*a)+m*(x+y*b) := by
      calc
        _ = (l+m)*x + y*(l*a+m*b) := by rw [hs, he, one_mul]
        _ = _ := by ring
    rw [hf]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hm]
  have hh : δ < l * test p q x y R D a + m * test p q x y R D b := by
    rcases hl.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_add, show m = 1 by linarith, one_mul]
      exact right
    · have h1 := mul_lt_mul_of_pos_left left h0
      have h2 := mul_le_mul_of_nonneg_left right.le hm
      have h3 : l*δ+m*δ=δ := by rw [← add_mul, hs, one_mul]
      linarith only [h1,h2,h3]
  refine lt_of_lt_of_le hh ?_
  unfold test
  have h1 : (l+m)*p=p := by rw [hs,one_mul]
  have h2 : q*(l*a+m*b)=q*t := by rw [he]
  linarith only [h1,h2,ht,mul_le_mul_of_nonneg_left h hR]

theorem eliminate_tail {J t z : ℝ} (hj : 0 < J) :
    -(t^2/(4*J)) ≤ J*z^2 - t*z := by
  rw [neg_le, le_div_iff₀ (by positivity : 0 < 4*J)]
  nlinarith only [sq_nonneg (2*J*z-t)]

theorem tail_fourth {d z L V : ℝ}
    (h : V ≤ d^4 + 2*d^2*L) (he : 9*L ≤ z^2) :
    3*V/4 ≤ 3*d^4/4 + d^2*z^2/6 := by
  linarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg d)]

theorem low_modes (a x c u b y s g μ : ℝ) :
    s*a*(a*(-1+μ/2+3*μ*u/4)+3*μ/4*(a^2*x+y)) +
    s*g*a*μ*(a^3/4+3*a*b/4)-s*x*μ*a^3/4 -
    (9-5*μ/4+3*μ*c^2/4)*(s*g*a*x-s*c^2) - 3*μ*a*s*y/4 +
    μ*g*s*x/4 =
    s*a^2*(-1+μ/2+3*μ*u/4+g*μ*(a^2+3*b)/4) +
    (9-5*μ/4+3*μ*c^2/4)*s*c^2 +
    s*x*(μ*a^3/2-g*a*(9-5*μ/4+3*μ*c^2/4)+μ*g/4) := by
  ring

theorem dissipation_identity {μ F₂ kF H₂ : ℝ}
    (h : μ*H₂ = F₂ - μ*kF/2 + μ^3/16) :
    2*F₂-μ*kF = 2*μ*(H₂-μ^2/16) := by
  linarith

theorem dual_gap {s μ H N : ℝ}
    (hs : 2/5 ≤ s) (hm : 287/100 ≤ μ)
    (hn : 0 ≤ N) (hu : N^2 ≤ 2)
    (hd : s/1000 < (H - μ/4)*N) :
    1/500 < 2*μ*(H^2-μ^2/16) := by
  have h1 : N ≤ 3/2 := by nlinarith
  have h2 : 1/4000 < H-μ/4 := by
    by_contra! he
    have hx := mul_le_mul_of_nonneg_right he hn
    linarith
  have h3 : 1/4000 * (287/200 : ℝ) < (H-μ/4)*(H+μ/4) := by
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h2 (by linarith)
      (by norm_num) (by linarith)
  have h4 := mul_lt_mul_of_pos_left h3 (by linarith : 0 < 2*μ)
  linarith

#print axioms perspective
#print axioms endpoints
#print axioms eliminate_tail
#print axioms tail_fourth
#print axioms low_modes
#print axioms dissipation_identity
#print axioms dual_gap

end FiveQuestions.ThirdLevel
