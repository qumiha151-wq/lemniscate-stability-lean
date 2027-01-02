module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! The temporal step of TimeAverage. The spatial defect and the count
inequalities are inputs, including at times of multiple curvature zeros. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.TimeAverage

theorem lesser_source {a z m : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hu : m ≤ a^3) (hv : m^2 ≤ z^3) :
    m ≤ a*z := by
  rcases le_total (a^2) z with h|h
  · exact hu.trans (by nlinarith only [mul_le_mul_of_nonneg_left h ha])
  by_contra! he
  have hs := mul_le_mul_of_nonneg_right h (sq_nonneg z)
  have ht := pow_lt_pow_left₀ he (mul_nonneg ha hz) (show (2 : ℕ) ≠ 0 by decide)
  nlinarith only [hv,hs,ht]

def reg (A : ℝ → ℝ) (r x : ℝ) := (A x+r^3)^((2:ℝ)/3)
def slope (A F : ℝ → ℝ) (r x : ℝ) :=
  F x*((2:ℝ)/3)*(A x+r^3)^((2:ℝ)/3-1)

theorem regularize {A : ℝ → ℝ} {x r : ℝ} {F : ℝ → ℝ}
    (hr : 0 < r) (hA : 0 ≤ A x) (hd : HasDerivAt A (F x) x) :
    HasDerivAt (reg A r) (slope A F r x) x := by
  exact (hd.add_const (r^3)).rpow_const (Or.inl (show A x+r^3 ≠ 0 by positivity))

theorem scalar {A F : ℝ → ℝ} {x z r m c C : ℝ}
    (hr : 0 < r) (ha : 0 ≤ A x) (hz : 0 ≤ z) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hm : m ≤ A x) (hz' : m^2 ≤ z^3)
    (h : F x + 3*c*A x ≤ 3*C*m) :
    slope A F r x + 2*c*reg A r x ≤ 2*C*z+2*c*r^2 := by
  let a := (A x+r^3)^((1:ℝ)/3)
  have hx : 0 < A x+r^3 := by positivity
  have hp : 0 < a := Real.rpow_pos_of_pos hx _
  have h3 : a^3 = A x+r^3 := by
    simpa [a, one_div] using Real.rpow_inv_natCast_pow hx.le (show (3:ℕ) ≠ 0 by decide)
  have ha' : r ≤ a := by
    by_contra! hlt
    have hlt' := pow_lt_pow_left₀ hlt hp.le (show (3 : ℕ) ≠ 0 by decide)
    linarith only [ha,h3,hlt']
  have hm' := lesser_source hp.le hz
    (show m ≤ a^3 by linarith [show 0 ≤ r^3 by positivity]) hz'
  have hu : a*slope A F r x = 2*F x/3 := by
    unfold a slope
    rw [mul_left_comm, ← Real.rpow_add hx, show (1:ℝ)/3+(2/3-1)=0 by norm_num,
      Real.rpow_zero]
    ring
  have hv : a*reg A r x = A x+r^3 := by
    unfold a reg
    rw [← Real.rpow_add hx, show (1:ℝ)/3+2/3=1 by norm_num, Real.rpow_one]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu,congrArg (fun t : ℝ => 2*c*t) hv,h,
    mul_le_mul_of_nonneg_left hm' hC,
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ c*r^2 by positivity)]

def drift (A F : ℝ → ℝ) (a c r t : ℝ) :=
  (1+c*(t-a))*slope A F r t+c*reg A r t

/-- The affine integrating factor works on every subinterval of a unit block. -/
theorem block_aux {A F Z : ℝ → ℝ} {a b c C r : ℝ} (ha : a ≤ b) (hb : b ≤ a+1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ x ∈ Icc a b, 0 ≤ A x ∧ 0 ≤ Z x ∧ HasDerivAt A (F x) x ∧
      ∃ m : ℝ, m ≤ A x ∧ m^2 ≤ Z x ^ 3 ∧ F x + 3*c*A x ≤ 3*C*m)
    (hi : IntervalIntegrable (drift A F a c r) volume a b)
    (hz : IntervalIntegrable Z volume a b) :
    (1+c*(b-a))*reg A r b ≤
      reg A r a+(1+c)*(2*C*(∫ x in a..b, Z x)+(b-a)*(2*c*r^2)) := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t => (1+c*(t-a))*reg A r t) (drift A F a c r x) x := by
    rw [uIcc_of_le ha] at hx
    obtain ⟨hp,_,hf,_⟩ := h x hx
    have hq := (((hasDerivAt_id' x).sub_const a).const_mul c).const_add 1
    unfold drift
    convert hq.mul (regularize hr hp hf) using 1 <;> first | rfl | ring
  have hj : IntervalIntegrable (fun _ : ℝ => 2*c*r^2) volume a b :=
    intervalIntegrable_const
  have hw := intervalIntegral.integral_mono_on ha hi
      (((hz.const_mul (2*C)).add hj).const_mul (1+c)) (by
    intro x hx
    obtain ⟨hA,hZ,_,m,hm,hZ',he⟩ := h x hx
    have ht := scalar hr hA hZ hc hC hm hZ' he
    have hn : 0 ≤ reg A r x := by unfold reg; positivity
    have h1 := mul_nonneg hc (sub_nonneg.mpr hx.1)
    have h2 : 1+c*(x-a) ≤ 1+c := by
      nlinarith only [mul_le_mul_of_nonneg_left (show x-a ≤ 1 by linarith [hx.2]) hc]
    change drift A F a c r x ≤ (1+c)*(2*C*Z x + 2*c*r^2)
    unfold drift
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+c*(x-a) by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*C*Z x + 2*c*r^2 by positivity),
      mul_nonneg hc hn, mul_nonneg h1 (mul_nonneg hc hn)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hz.const_mul (2*C)) hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hw
  linarith only [hw]

theorem block {A F Z : ℝ → ℝ} {a b c C : ℝ} (ha : a ≤ b) (hb : b ≤ a+1)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc a b, 0 ≤ A x ∧ 0 ≤ Z x ∧ HasDerivAt A (F x) x ∧
      ∃ m : ℝ, m ≤ A x ∧ m^2 ≤ Z x ^ 3 ∧ F x + 3*c*A x ≤ 3*C*m)
    (hi : ∀ r : ℝ, 0 < r → IntervalIntegrable (drift A F a c r) volume a b)
    (hz : IntervalIntegrable Z volume a b) :
    (1+c*(b-a))*A b^((2:ℝ)/3) ≤
      A a^((2:ℝ)/3)+(1+c)*(2*C*(∫ x in a..b, Z x)) := by
  have hcont (x : ℝ) : Continuous (fun r => reg A r x) := by
    unfold reg
    exact (continuous_const.add (continuous_id.pow 3)).rpow_const
      (fun _ => Or.inr (by norm_num))
  have hl : Continuous (fun r => (1+c*(b-a))*reg A r b) :=
    continuous_const.mul (hcont b)
  have hr : Continuous (fun r => reg A r a +
      (1+c)*(2*C*(∫ x in a..b, Z x)+(b-a)*(2*c*r^2))) := by
    exact (hcont a).add (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.mul (continuous_id.pow 2)))))
  have hs := le_of_tendsto_of_tendsto (hl.tendsto (0:ℝ) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (hr.tendsto (0:ℝ) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (by
      filter_upwards [self_mem_nhdsWithin] with r hr'
      exact block_aux ha hb hc hC hr' h (hi r hr') hz)
  simpa [reg] using hs

/-- Summing a damped recurrence directly in any power at least one. -/
theorem discounted {X z : ℕ → ℝ} {a d p : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 < d) (hd' : d ≤ 1) (hp : 1 ≤ p)
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i : ℕ, X (i+1) ≤ a*(1-d)*X i + z i) (n : ℕ) :
    (1-a)*d^p * ∑ i ∈ Finset.range n, X (i+1)^p ≤
      a*d^p*X 0^p + ∑ i ∈ Finset.range n, z i^p := by
  have step (i : ℕ) : d^p*X (i+1)^p ≤ a*d^p*X i^p + z i^p := by
    have hi := hx i
    have hj := hx (i+1)
    have hz' := hz i
    rcases le_total (X (i+1)) (a*X i) with hl|hl
    · have h1 := Real.rpow_le_rpow hj hl (show 0 ≤ p by linarith)
      rw [Real.mul_rpow ha hi] at h1
      have h2 := Real.rpow_le_self_of_le_one ha ha' hp
      linarith only [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hd.le p),
        mul_le_mul_of_nonneg_right h2
          (mul_nonneg (Real.rpow_nonneg hd.le p) (Real.rpow_nonneg hi p)),
        Real.rpow_nonneg hz' p]
    · have hh : d*X (i+1) ≤ z i := by
        linarith only [h i, mul_le_mul_of_nonneg_left hl
          (sub_nonneg.mpr hd')]
      have h1 := Real.rpow_le_rpow (mul_nonneg hd.le hj) hh (show 0 ≤ p by linarith)
      rw [Real.mul_rpow hd.le hj] at h1
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  have hh : (1-a)*d^p * (∑ i ∈ Finset.range n, X (i+1)^p) +
      a*d^p*X n^p ≤ a*d^p*X 0^p + ∑ i ∈ Finset.range n, z i^p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith only [ih,step n]
  exact (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha (Real.rpow_nonneg hd.le p))
      (Real.rpow_nonneg (hx n) p))).trans hh

/-- Passing from one choice of angular window to the next. -/
theorem switch {b₀ b₁ x₀ x₁ d v : ℝ} (h₀ : x₀ ≤ b₀)
    (h₁ : b₁-x₁ ≤ d) (hv : |x₁-x₀| ≤ v) :
    b₁ ≤ b₀+d+v := by
  linarith only [h₀,h₁, (abs_le.mp hv).2]

theorem accumulate {b y a : ℕ → ℝ} {C : ℝ}
    (h : ∀ i, b (i+1) ≤ b i + C*a i)
    (hy : ∀ i, y i ≤ b i + C*a i) (n : ℕ) :
    y n ≤ b 0+C*∑ i ∈ Finset.range (n+1), a i := by
  have hb : b n ≤ b 0 + C*∑ i ∈ Finset.range n, a i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,h n]
  rw [Finset.sum_range_succ]
  linarith only [hb,hy n]

theorem angle_balance {R : ℝ} (h : 1 ≤ R) :
    R^21/R + R^6*R^14 + R*R^14 + R^18 ≤ 4*R^20 := by
  have hp : 0 < R := by linarith
  have he : R^21/R = R^20 := by field_simp
  rw [he]
  linarith only [pow_le_pow_right₀ h (show 15 ≤ 20 by decide),
    pow_le_pow_right₀ h (show 18 ≤ 20 by decide)]

theorem angle_exponent {z : ℝ} (hz : 0 ≤ z) :
    (z ^ ((3:ℝ)/2)) ^ ((20:ℝ)/21) = z ^ ((10:ℝ)/7) := by
  rw [← Real.rpow_mul hz]
  norm_num

theorem final_balance {H g x y : ℝ} (hp : 0 < H)
    (h : H^15*g = y) (hx : x = H^13*g*y^2) :
    y^3/H^2 + H^13*g*y^2 = 2*x := by
  rw [hx, ← h]
  field_simp
  ring

theorem final_exponents :
    (3:ℝ)/2 - (2/5)*(1/6) = 43/30 ∧
    (1:ℝ) + (13/5)*(1/6) = 43/30 ∧
    (1:ℝ) - (13/5)*(1/3) = 2/15 ∧
    (10:ℝ)/7 < 43/30 ∧ (43:ℝ)/30 < 13/9 ∧ (13:ℝ)/9 < 3/2 := by
  norm_num

#print axioms lesser_source
#print axioms regularize
#print axioms scalar
#print axioms block_aux
#print axioms block
#print axioms discounted
#print axioms switch
#print axioms accumulate
#print axioms angle_balance
#print axioms angle_exponent
#print axioms final_balance
#print axioms final_exponents
end FiveQuestions.TimeAverage
