module

public import Flux
import all Flux

/-! Joining one or three changes of sign, and compensating the moving centre.
The two local flux inequalities are hypotheses here. They are independently
checked by the real-arithmetic and Bernstein computations. -/
public noncomputable section
open Set MeasureTheory FiveQuestions.Flux
namespace FiveQuestions.Six

def l₀ : ℝ := 4003/2500
def l₁ : ℝ := -3853/2500

theorem gain : l₀ + l₁ = 3/50 := by unfold l₀ l₁; norm_num

theorem passage {L W V : ℝ → ℝ} {s t : ℝ} (ht : s ≤ t)
    (hl : IntervalIntegrable L volume s t)
    (hv : IntervalIntegrable V volume s t)
    (hw : ∀ x ∈ Icc s t, HasDerivAt W (V x) x)
    (hd : ∀ x ∈ Icc s t, 0 ≤ L x + V x) :
    W s - W t ≤ ∫ x in s..t, L x := by
  have hh : ∀ x ∈ uIcc s t, HasDerivAt W (V x) x := by
    rw [uIcc_of_le ht]
    exact hw
  have h := intervalIntegral.integral_nonneg (μ := volume) ht hd
  rw [intervalIntegral.integral_add hl hv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh hv] at h
  linarith only [h]

theorem one {a b e f c d : ℝ} (h : l₀ ≤ a+b)
    (hl : a-e ≤ c) (hr : b-f ≤ d) :
    l₀-e-f ≤ c+d := by linarith only [h,hl,hr]

theorem three {a b m n p q e f c d x y : ℝ}
    (h : l₁ ≤ a+b) (hl : a-m ≤ c) (hr : b-n ≤ d)
    (hl' : m ≤ p) (hr' : n ≤ q) (h₃ : p-e ≤ x) (h₄ : q-f ≤ y) :
    l₁-e-f ≤ c+d+x+y := by linarith only [h,hl,hr,hl',hr',h₃,h₄]

def fee (j : ℕ) : ℝ := if j = 0 then l₀ else l₁

theorem pair {j k : ℕ} (h : (2*j+1)+(2*k+1) ≤ 4)
    {P Q a b c d : ℝ}
    (hl : fee j-a-b ≤ P) (hr : fee k-c-d ≤ Q)
    (ha : a ≤ 1/200) (hb : b ≤ 1/200) (hc : c ≤ 1/200) (hd : d ≤ 1/200) :
    1/25 ≤ P+Q := by
  unfold fee at hl hr
  split at hl <;> split at hr
  · unfold l₀ at *
    linarith
  · linarith [gain]
  · linarith [gain]
  · omega

theorem shifted_balance {a a₁ u p h g f w : ℝ → ℝ} {x b b₁ a₂ R W t y : ℝ}
    (ha : HasDerivAt a (2*(h x+y)*a₁ x) x) (ha₁ : HasDerivAt a₁ (2*(h x+y)*a₂) x)
    (hu : HasDerivAt u (p x) x) (hp : HasDerivAt p ((f x-u x^3)/2) x)
    (hh : HasDerivAt h (1+u x*g x+t) x) (hf : HasDerivAt f (w x) x)
    (hw : HasDerivAt w W x) :
    HasDerivAt (fun z => transport (a z) (a₁ z) (u z) (p z) (h z) (f z) (w z))
      (change (a x) b (a₁ x) b₁ R (u x) (g x) (f x) W +
        diss (a x) b (a₁ x) b₁ a₂ R (u x) (p x) (h x) (g x) (f x) +
        (2*a₁ x*y*(-2*u x*w x+2*p x*f x)+8*a₂*y*h x*u x*f x+4*a₁ x*u x*f x*t)) x := by
  have he := (ha.mul (((hu.const_mul (-2)).mul hw).add
    ((hp.const_mul 2).mul hf))).add ((((ha₁.const_mul 4).mul hh).mul hu).mul hf)
  unfold transport change diss
  convert he using 1 <;> first | rfl | (simp only [Pi.mul_apply, Pi.add_apply]; ring)

theorem correction (x y w a b c : ℝ) :
    a*x + b*y + 4*c*x - (44/25)*(x+w*y) =
      (a-46/25)*x + 4*(c+1/50)*x + (b-44/25*w)*y := by ring

theorem first_variation (s U G : ℝ) (hs : s^2=1) :
    ((-1/50*s^2+9/10)*(-2*s*G)+2*(47/25)*s*U)+
      44/25*(-s*U+s*G)-2*s*U = 0 := by rw [hs]; ring

theorem loss_of_groups {n m k r : ℕ}
    (h : n = k+m+r) (hgap : r ≤ m) (g : ℕ) (e : k ≤ g) :
    n ≤ g+2*m := by omega

theorem switching_budget {n m k G J : ℝ}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hg : 0 ≤ G)
    (h : n^2 ≤ k+2*m^2) (hk : k ≤ G^2)
    (hj : J = if 6 ≤ n^2 then m^3 else 0) :
    n^3 ≤ 27*(8+G^3)+27*J := by
  have cube {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : u^3 ≤ v^3 :=
    pow_le_pow_left₀ hu hv 3
  rw [hj]
  split
  · by_cases he : m ≤ G
    · have ha : n ≤ 3*G := by nlinarith only [h,hk,he,hm,hg,hn]
      linarith only [cube hn ha,pow_nonneg hm 3]
    · have ha : n ≤ 3*m := by nlinarith only [h,hk,lt_of_not_ge he,hm,hg,hn]
      linarith only [cube hn ha,pow_nonneg hg 3]
  · have ha : n ≤ 3 := by nlinarith
    linarith only [cube hn ha,pow_nonneg hg 3]

theorem charge_rise {A F J : ℝ → ℝ} {a b c K B : ℝ}
    (ht : a ≤ b) (h : ∀ x ∈ Icc a b,
        HasDerivAt A (F x) x ∧ K ≤ c*A x ∧ F x+c*A x ≤ K+B*J x)
    (hi : IntervalIntegrable F volume a b)
    (hj : IntervalIntegrable J volume a b) :
    A b-A a ≤ B*∫ x in a..b, J x := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt A (F x) x := by
    rw [uIcc_of_le ht] at hx
    exact (h x hx).1
  have he := intervalIntegral.integral_mono_on ht hi (hj.const_mul B) (by
    intro x hx
    linarith only [(h x hx).2.1,(h x hx).2.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,intervalIntegral.integral_const_mul] at he
  exact he

theorem join {H₀ H₁ H₂ B C D R S X Δ : ℝ}
    (hc : 0 ≤ C) (h₁ : H₁-H₀+R ≤ B+C*X)
    (h₂ : H₂-H₁+S ≤ C*Δ-2*B)
    (hd : 0 ≤ B) (h : X+Δ ≤ D) :
    H₂-H₀+(R+S) ≤ C*D := by
  linarith only [h₁,h₂,hd,mul_le_mul_of_nonneg_left h hc]

theorem chain {n : ℕ} {H R Z : ℕ → ℝ} {C B : ℝ}
    (h : ∀ i < n, H (i+1)-H i+R i ≤ C*Z i)
    (g : H (n+1)-H n+R n ≤ B+C*Z n) :
    H (n+1)-H 0+∑ i ∈ Finset.range (n+1), R i ≤ B+C*∑ i ∈ Finset.range (n+1), Z i := by
  have hp : H n-H 0+∑ i ∈ Finset.range n, R i ≤ C*∑ i ∈ Finset.range n, Z i := by
    clear g
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith only [ih (fun i hi => h i (by omega)),h k (by omega)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  linarith only [hp,g]

#print axioms gain
#print axioms passage
#print axioms one
#print axioms three
#print axioms pair
#print axioms shifted_balance
#print axioms correction
#print axioms first_variation
#print axioms loss_of_groups
#print axioms switching_budget
#print axioms charge_rise
#print axioms join
#print axioms chain
end FiveQuestions.Six
