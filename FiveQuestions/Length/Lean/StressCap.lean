import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimates in curvature units set by the root mean square.
The integration over each lobe is described in Stress.zh.md. -/

noncomputable section
namespace FiveQuestions.Stress

def density (a f : ℝ) := f^2 - a*f - a^2 + 1
def defect (a f : ℝ) := (a-1)^2 + (f-a)^2
def gap (a : ℝ) := 1 - 5/4*a^2
def test (a : ℝ) := (8/5) * (1 + (8/25)*a^4)
def price (a : ℝ) :=
  (999/1000)*(8/5)*(a - (5/12)*a^3 + (8/25)*(a^5/5 - (5/28)*a^7))

theorem small_height {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 89/100) (f : ℝ) :
    0 ≤ gap a ∧
    defect a f / 1000000 + 999/1000 * gap a ≤ density a f := by
  have he : a^2 ≤ (89/100:ℝ)^2 := by nlinarith [mul_self_le_mul_self ha hb]
  unfold defect gap density
  constructor
  · linarith
  · nlinarith only [ha, he, sq_nonneg (f - a/2), sq_nonneg f]

theorem speed {a p : ℝ} (hc : a^4 + 4*p^2 ≤ (5/4:ℝ)^2) :
    p * test a ≤ 1 := by
  have hu : 0 ≤ a^4 := by positivity
  have hn : 0 ≤ (1 + (8/25)*a^4)^2 := sq_nonneg _
  have hw : 0 ≤ a^8 := by positivity
  have hv : 0 ≤ a^12 := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr hc) hn
  unfold test
  nlinarith only [hm, hw, hv, sq_nonneg (p * ((8/5) * (1 + (8/25)*a^4)) - 1)]

theorem crossing {a p : ℝ} (ha : 0 ≤ a) (hb : a ≤ 89/100)
    (hc : a^4 + 4*p^2 ≤ (5/4:ℝ)^2) (f : ℝ) :
    defect a f / 1000000 + (999/1000 * gap a * test a)*p ≤ density a f := by
  obtain ⟨hg, hd⟩ := small_height ha hb f
  nlinarith only [hd, mul_le_mul_of_nonneg_left (speed hc) hg]

theorem payment {p : ℝ} (hc : (89/100:ℝ)^4 + 4*p^2 ≤ (5/4:ℝ)^2) :
    2*p + 1/500 ≤ price (89/100) - price 0 := by
  unfold price
  nlinarith only [hc, sq_nonneg (2*p - 967/1000)]

theorem join {p q a b c x y z : ℝ}
    (ha : (89/100:ℝ)^4 + 4*p^2 ≤ (5/4:ℝ)^2)
    (hb : (89/100:ℝ)^4 + 4*q^2 ≤ (5/4:ℝ)^2)
    (hl : x/1000000 + price (89/100) - price 0 ≤ a)
    (hr : z/1000000 + price (89/100) - price 0 ≤ c)
    (hm : y/8 - 2*(p+q) ≤ b) (hy : 0 ≤ y) :
    (x+y+z)/1000000 + 1/250 ≤ a+b+c := by
  linarith only [payment ha, payment hb, hl, hr, hm, hy]

theorem count {q N b d m : ℝ} (hd : 0 < d)
    (hm : m*d ≤ 4*b*N) (hl : (q-m)*b^2 ≤ q) :
    (b^2 - 1)*d*q ≤ 4*b^3*N := by
  nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg b),
    mul_le_mul_of_nonneg_right hl hd.le]

theorem product_rate {U l q A B v D : ℝ} (hU : U = q^2) (hq : 0 < q)
    (hl : 0 < l) (he : v = U*l^4/2 * (A-B)) (hs : D ≤ q*(B-A)) :
    v ≤ -q*l^4/2 * D := by
  rw [he, hU]
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ q*l^4/2 by positivity)]

end FiveQuestions.Stress
#print axioms FiveQuestions.Stress.small_height
#print axioms FiveQuestions.Stress.speed
#print axioms FiveQuestions.Stress.crossing
#print axioms FiveQuestions.Stress.payment
#print axioms FiveQuestions.Stress.join
#print axioms FiveQuestions.Stress.count
#print axioms FiveQuestions.Stress.product_rate
