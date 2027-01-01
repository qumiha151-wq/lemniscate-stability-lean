module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Peak stress, time tails and powers in the estimate for physical flows. -/
public noncomputable section
open MeasureTheory Set
namespace FiveQuestions.FreePeak

/-- Comparison of the slopes of the two negative fourth powers.
    g is the oscillator average and p is pi. -/
theorem slope {g p : ℝ} (hg : 0 < g) (hp : 314/100 ≤ p) :
    4*((4374/3125)*p^2*g) < 81*p^6*(3*g)/4096 := by
  have hp₀ : 0 < p := by linarith
  have hp₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 314/100) hp 4
  have hx : 4*(4374/3125) < 81*p^4*3/4096 := by linarith
  nlinarith only [mul_lt_mul_of_pos_right hx (show 0 < p^2*g by positivity)]

/-- At the short-arc scale, a local eighth-power estimate implies
a cubic bound. The input m is the eighth root of the remaining energy,
and c bounds the eighth root of the rescaled loss. -/
theorem short_arc {H m d c e : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hc : 0 ≤ c)
    (h : H^8 ≤ m^8*e^2*d^3) (ht : e^6*d ≤ c^8) :
    H^3 ≤ m^3*c*d := by
  by_contra! hb
  have ha := pow_lt_pow_left₀ hb (show 0 ≤ m^3*c*d by positivity)
    (by decide : (8:ℕ) ≠ 0)
  have hp := pow_le_pow_left₀ (show 0 ≤ H^8 by positivity) h 3
  have hq := mul_le_mul_of_nonneg_left ht (show 0 ≤ m^24*d^8 by positivity)
  linarith only [ha,hp,hq]

/-- Nonvanishing energy in a shrinking interval. The two inputs are
the dimensionless short and long scale factors in the peak estimate. -/
theorem peak_arc {H d l ρ b c e : ℝ}
    (hd : 0 < d) (he : 0 < e) (hr : 0 < ρ) (hc : 0 < c)
    (hb : 0 < b) (hl : l = ρ*H^2/d)
    (h₁ : b*d ≤ H^3) (h₂ : e^6*d ≤ c) :
    ρ*b ≤ H*l ∧ ρ^6*b^5/c ≤ (H*l^2/e^2)^3 := by
  rw [hl]
  constructor
  · field_simp
    linarith only [h₁]
  · have h := pow_le_pow_left₀ (show 0 ≤ b*d by positivity) h₁ 5
    have hk := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (b*d)^5 by positivity)
    field_simp
    nlinarith only [hk, mul_le_mul_of_nonneg_right h hc.le]

/-- At bounded age the compact-window excess is controlled by a
small multiple of one plus the clock loss. -/
theorem slab {H d : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε)
    (hh : ContinuousOn H (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hl : (∫ t in a..b, d t) ≤ 1)
    (hbound : ∀ t ∈ Icc a b, H t ^ 3 ≤ ε*(1+d t)) :
    (∫ t in a..b, H t ^ 3) ≤ ε*(b-a+1) := by
  have hi : IntervalIntegrable (fun t => H t ^ 3) volume a b :=
    (hh.pow 3).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable d volume a b := hd.intervalIntegrable_of_Icc hab
  have h₁ : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b :=
    intervalIntegrable_const
  have heq := intervalIntegral.integral_mono_on hab hi ((h₁.add hj).const_mul ε) hbound
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₁ hj,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] at heq
  exact heq.trans (mul_le_mul_of_nonneg_left (add_le_add_right hl _) he)

/-- Tail integration using the eighth root of the energy as coordinate.
    There is no upper bound on the length of the time interval. -/
theorem tail {m H : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : 0 ≤ C) (hm : ∀ x ∈ Icc a b, 0 ≤ m x)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ m x)
    (h' : ContinuousOn (deriv m) (Icc a b))
    (hh : ContinuousOn H (Icc a b))
    (hb : ∀ t ∈ Icc a b, H t ^ 3 ≤ C * m t^3 * (-(8*m t^7*deriv m t))) :
    (∫ t in a..b, H t ^ 3) ≤ 8/11*C*m a^11 := by
  let F := fun t => -(8/11)*C*m t^11
  let G := fun t => C * m t^3 * (-(8*m t^7*deriv m t))
  have hg : ∀ t ∈ uIcc a b, HasDerivAt F (G t) t := by
    rw [uIcc_of_le hab]
    intro t ht
    have h := (((hd t ht).hasDerivAt).pow 11).const_mul (-(8/11)*C)
    convert h using 1 <;> first | rfl | (dsimp only [G]; norm_num; ring)
  have hm' : ContinuousOn m (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hgi : IntervalIntegrable G volume a b :=
    ((continuousOn_const.mul (hm'.pow 3)).mul
      (((continuousOn_const.mul (hm'.pow 7)).mul h').neg)).intervalIntegrable_of_Icc hab
  have hi : IntervalIntegrable (fun t => H t ^ 3) volume a b :=
    (hh.pow 3).intervalIntegrable_of_Icc hab
  have hl := intervalIntegral.integral_mono_on hab hi hgi hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgi] at hl
  have hm₁ := hm b ⟨hab,le_rfl⟩
  unfold F at hl
  linarith only [hl,show 0 ≤ C*m b^11 by positivity]

#print axioms slope
#print axioms short_arc
#print axioms peak_arc
#print axioms slab
#print axioms tail
end FiveQuestions.FreePeak
