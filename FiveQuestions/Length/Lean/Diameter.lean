module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Contact points, logarithmic estimate and the limiting diameter. -/
public noncomputable section
open Set MeasureTheory
namespace FiveQuestions.Diameter

/-- Tilt the relative weights of stress and position by changing age.
    Here q is squared radius, r is rescaled stress, and h is the change
    of the square root of the position weight. -/
theorem contact {r q m h : ℝ}
    (hm : 0 < m) (hh : 0 < h) (ha : h ≤ 1/20) (hb : h ≤ m/12)
    (hq : 0 ≤ q) (hu : r+q ≤ m+h^2)
    (hl : (1-h)*m ≤ r+(1-h)^2*q) :
    m/3 ≤ r ∧ m+h^2-(r+q) ≤ (1+m)*h := by
  have h₁ : (2-h)*q ≤ m+h := by
    apply le_of_mul_le_mul_left _ hh
    nlinarith only [hu,hl]
  have h₂ : q ≤ 3*m/5 := by
    nlinarith only [h₁, hb, hm, mul_le_mul_of_nonneg_right ha hq]
  have h₃ : (1-h)*m ≤ r+q := by
    have hx : (1-h)^2 ≤ 1 := by nlinarith
    linarith only [hl,mul_le_mul_of_nonneg_right hx hq]
  constructor
  · nlinarith only [h₂,h₃,hm,mul_le_mul_of_nonneg_right ha hm.le]
  · nlinarith only [h₃,mul_le_mul_of_nonneg_right (show h ≤ 1 by linarith) hh.le]

/-- Local production of the weighted logarithm after subtracting the
    derivative of the spatial flux. r is rho, a is rho_a, b is f_a. -/
theorem production {r a b r₂ b₂ f p v : ℝ} :
    (r^2*r₂ + r*a^2/2 - 2*r^3*p^2+2*r)*f
    + r*(r*a*b + r^2*(b₂+b^2) + 2*v)
    - (2*r*a^2*f + r^2*r₂*f + r^2*a*b + 3*r^2*a*b + r^3*b₂)
    = r^3*b^2 - 3*r^2*a*b + 2*r*v +
      f*(2*r - 3*r*a^2/2 - 2*r^3*p^2) := by
  ring

/-- The lower bound holds even where the stress is small. -/
theorem absorb {r a b f p v : ℝ} (hr : 0 ≤ r) (hf : f ≤ -4) (hv : 0 ≤ v) :
    (r^3*b^2+r*v)/2 + 2*r*f ≤
    r^3*b^2 - 3*r^2*a*b + 2*r*v +
      f*(2*r - 3*r*a^2/2 - 2*r^3*p^2) := by
  have h₁ : 0 ≤ 3*r*a^2/2+2*r^3*p^2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hf h₁,
    mul_nonneg hr (sq_nonneg (r*b-3*a)), mul_nonneg hr (sq_nonneg a),
    mul_nonneg hr hv, show 0 ≤ r^3*p^2 by positivity]

/-- The logarithmic oscillation cannot destroy a contact point on
    a compact subarc whose stress is bounded below. -/
theorem propagate {H f g C K : ℝ} (hh : 0 < H)
    (hK : K ≤ H/8) (hc : C ≤ H/64)
    (hg : g ≤ -H/2+K) (ho : (f-g)^2 ≤ C*H) :
    f ≤ -H/4 := by
  have h₁ : f-g ≤ H/8 := by
    by_contra! h
    nlinarith only [ho,mul_le_mul_of_nonneg_right hc hh.le,
      mul_self_lt_mul_self (show 0 ≤ H/8 by linarith) h]
  linarith

/-- Phase on a diameter with squared radius m. -/
theorem phase_mass (m : ℝ) :
    (∫ s in (0:ℝ)..Real.pi, m * Real.sin s ^ 2) = Real.pi * m / 2 := by
  let y := fun s : ℝ => m / 2 * (s - Real.sin s * Real.cos s)
  have hd : ∀ s ∈ uIcc (0:ℝ) Real.pi,
      HasDerivAt y (m * Real.sin s ^ 2) s := by
    intro s _
    have hv := ((hasDerivAt_id' s).sub
      ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))).const_mul (m/2)
    convert hv using 1
    <;> first | rfl | nlinarith only [congrArg (fun x : ℝ => m*x) (Real.sin_sq_add_cos_sq s)]
  have hi : IntervalIntegrable (fun s : ℝ => m * Real.sin s ^ 2) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [y,Real.sin_zero,Real.sin_pi]
  ring

/-- The semicircle density, in squared form, and the nonnegative choice
    of root on a half period. -/
theorem profile {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc 0 Real.pi) :
    0 ≤ r*Real.sin s ∧ (r*Real.sin s)^2 = r^2 - (r*Real.cos s)^2 ∧
    r^2 * Real.sin s ^ 2 = (r*Real.sin s)*(r*Real.sin s) := by
  refine ⟨mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2), ?_, by ring⟩
  rw [mul_pow,mul_pow]
  linarith only [congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq s)]

/-- Combine a complete projected crossing with the phase cost of
    the two traversals. Here a is sqrt(P/pi) and r is sqrt(m). -/
theorem length_bound {a r L p : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hp : 2 < p)
    (h : 4*r ≤ L) (hl : p*a^2+(4-p)*r^2 ≤ L*r) :
    4*a ≤ L ∧ (L = 4*a → r = a) := by
  rcases lt_trichotomy r a with hs|hs|hs
  · have h₁ : 0 < p*a-(4-p)*r := by
      nlinarith only [mul_lt_mul_of_pos_right hp ha,
        mul_lt_mul_of_pos_right hp hr,hs]
    have h₂ : 4*a < L := by
      apply lt_of_mul_lt_mul_right _ hr.le
      nlinarith only [hl,mul_pos (sub_pos.mpr hs) h₁]
    exact ⟨h₂.le,fun he => (h₂.ne he.symm).elim⟩
  · exact ⟨by linarith,fun _ => hs⟩
  · exact ⟨by linarith,by intro he; linarith⟩

#print axioms contact
#print axioms production
#print axioms absorb
#print axioms propagate
#print axioms phase_mass
#print axioms profile
#print axioms length_bound
end FiveQuestions.Diameter
