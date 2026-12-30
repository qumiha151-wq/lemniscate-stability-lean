module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Energy comparison after orthogonal projection of the force.
    The spatial and time estimates are separated at the phase bound. -/
public noncomputable section
open MeasureTheory Set Filter
namespace FiveQuestions.Bending

theorem initial_record {p g a b c K : ℝ}
    (hc : 0 < c) (hi : a ≤ b)
    (h : (1+K)*p ≤ a + K*g) (hs : K*g ≤ (1+K-c)*p) :
    p ≤ b/c := by
  apply (le_div_iff₀ hc).mpr
  linarith only [hi, h, hs]

theorem tangent_energy {D D₀ I : ℝ} (h : D₀ ≤ I) (e : 0 ≤ D - 2*I + D₀) :
    D₀ ≤ D := by linarith

theorem profile_cost (p : ℝ) :
    (6/5:ℝ)^5 * (4 * (15*p/16)^2 * (1-5/6)) = (729/500)*p^2 ∧
    (24/25:ℝ) * ((729/500)*p^2) = (4374/3125)*p^2 := by
  constructor <;> ring

theorem change_space {v r a b : ℝ} (hr : r^2 = v^5)
    (ha : a^2 = (25/4)*v^3*b^2) (w : ℝ) :
    (3/2)*(2*b)^2*v^3 + 3*v^5*w^2 =
       (24/25)*(a^2 + (25/8)*r^2*w^2) := by
  rw [hr, ha]
  ring

theorem relative_time {u c s : ℝ} (hc : 0 < c)
    (he : 1 + 4*c*s ≤ (u^4)⁻¹) :
    s ≤ ((u^4)⁻¹ - 1)/(4*c) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
  linarith only [he]

theorem loss {a z m p q D : ℝ}
    (hq : p^2 ≤ q) (hd : 0 ≤ D) (h : a*z*m^5 ≤ D*p^6) :
    a*z*m^5 ≤ D*q^3 := by
  have he := pow_le_pow_left₀ (sq_nonneg p) hq 3
  nlinarith only [h, mul_le_mul_of_nonneg_left he hd]

/-- This comparison is for a clock that can stop.  Only an almost
    everywhere inequality is used.  On a positive compact interval
    of a Lipschitz bending m, its inverse fourth power is also Lipschitz. -/
theorem clock_bound {m t : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hm : AbsolutelyContinuousOnInterval m a b)
    (ht : AbsolutelyContinuousOnInterval t a b)
    (hi : AbsolutelyContinuousOnInterval (fun x => (m x ^ 4)⁻¹) a b)
    (hp : ∀ x ∈ Icc a b, 0 < m x)
    (hl : ∀ᵐ x : ℝ, x ∈ Icc a b →
        c * deriv t x * m x ^ 5 ≤ -deriv m x) :
    (m a ^ 4)⁻¹ + 4*c*(t b - t a) ≤ (m b ^ 4)⁻¹ := by
  let G := fun x => (m x ^ 4)⁻¹ - 4*c*t x
  have hg : AbsolutelyContinuousOnInterval G a b := hi.sub (ht.const_mul (4*c))
  have hpos : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv G := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hm.ae_differentiableAt, ht.ae_differentiableAt, hl] with x hx hy h hxI
    have hu : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hx' := (hx hu).hasDerivAt
    have hy' := (hy hu).hasDerivAt
    have hp' := hp x hxI
    have hI := (hx'.pow 4).inv (show m x ^ 4 ≠ 0 by positivity)
    change 0 ≤ deriv G x
    rw [show deriv G x = _ from (hI.sub (hy'.const_mul (4*c))).deriv]
    have hz := h hxI
    norm_num
    field_simp
    nlinarith only [hz, mul_le_mul_of_nonneg_left hz (show 0 ≤ m x ^ 3 by positivity)]
  have H := intervalIntegral.integral_nonneg_of_ae_restrict hab hpos
  rw [hg.integral_deriv_eq_sub] at H
  unfold G at H
  linarith only [H]

theorem half_time {g p : ℝ} (hg : (456/1000:ℝ) ≤ g) (hp : 314/100 ≤ p) :
    151/10 < 4*((4374/3125)*p^2*g)*(3/5) := by
  have hu : (314/100:ℝ)^2 ≤ p^2 :=
    pow_le_pow_left₀ (by norm_num) hp 2
  nlinarith only [hu, mul_le_mul_of_nonneg_left hg (sq_nonneg p)]

theorem half_margin {g p u e : ℝ} (hg : (456/1000:ℝ) ≤ g) (hp : 314/100 ≤ p)
    (he : 1 + 4*((4374/3125)*p^2*g)*(3/5) ≤ (u^4)⁻¹)
    (herr : e ≤ 1/2000) : u + e ≤ 1/2 := by
  by_contra! h
  have hu : (999/2000:ℝ) ≤ u := by linarith only [h, herr]
  have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999/2000) hu 4
  have hpw : 0 < u^4 := by linarith only [hf]
  have hlo : (161/10:ℝ) < (u^4)⁻¹ := by linarith only [half_time hg hp, he]
  rw [← one_div, lt_div_iff₀ hpw] at hlo
  linarith only [hf, hlo]

#print axioms half_margin
#print axioms initial_record
#print axioms tangent_energy
#print axioms profile_cost
#print axioms change_space
#print axioms relative_time
#print axioms loss
#print axioms clock_bound
#print axioms half_time
end FiveQuestions.Bending
