import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Scalar amplitudes on a real two-dimensional invariant space.
The proof also applies at negative time. No spectral gap estimate is used. -/
noncomputable section
open Real Set MeasureTheory
namespace LengthGrowth.RotatingFront.RealPlanes


def action (h v k p : ℝ) := v*k^2 - 2*h*k*p + p^2

theorem action_identity (h v k p b c : ℝ) :
    (v-h^2)*(b*k+c*p)^2 + ((h*b+v*c)*k-(b+h*c)*p)^2 =
    (b^2+2*h*b*c+v*c^2)*action h v k p := by
  unfold action
  ring

variable {h v b c R : ℝ} {k p : ℝ → ℝ}

theorem action_evolves (dk : ∀ t, HasDerivAt k (p t) t)
    (dp : ∀ t, HasDerivAt p (-v*k t+2*h*p t) t) (t : ℝ) :
    action h v (k t) (p t) = exp (h*t)^2 * action h v (k 0) (p 0) := by
  let W := fun s => action h v (k s) (p s) * exp ((-2*h)*s)
  have d : ∀ s, HasDerivAt W 0 s := by
    intro s
    have hi := ((((dk s).pow 2).const_mul v).sub
      (((dk s).const_mul (2*h)).mul (dp s))).add ((dp s).pow 2)
    apply (hi.mul (((hasDerivAt_id' s).const_mul (-2*h)).exp)).congr_deriv
    norm_num
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
    (f := W) (f' := fun _ => (0:ℝ)) (fun s _ => d s) (continuous_const.intervalIntegrable ..)
  have hc : W t = W 0 := by apply sub_eq_zero.mp; rw [← hi]; simp
  unfold W at hc
  rw [mul_zero, exp_zero, mul_one] at hc
  rw [← hc]
  rw [mul_left_comm, ← exp_nat_mul,← exp_add]
  norm_num
  ring_nf
  simp

theorem action_max {k₀ p₀ : ℝ} (hh : |h| ≤ 3/10) (hv : 13/10 ≤ v) (hv' : v ≤ 8/5)
    (hk : |k₀| ≤ 8/5*R) (hp : |p₀| ≤ 8/5*R) :
    v * action h v k₀ p₀ ≤ (v-h^2)*(3*R)^2 := by
  have h0 : 0 ≤ v := by linarith
  have hR : 0 ≤ 8/5*R := (abs_nonneg _).trans hk
  have hk2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  have hp2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hk2 hp2
  have hx := mul_le_mul (mul_le_mul hh hk (abs_nonneg _) (by norm_num)) hp
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at hx
  have hD : action h v k₀ p₀ ≤ 1024/125 * R^2 := by
    unfold action
    linarith only [hp2,(neg_le_abs _).trans hx,mul_le_mul hv' hk2 (sq_nonneg _) (by norm_num)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h2
  have hw : 9*h^2 ≤ (9-1024/125)*v := by linarith only [hv,h2]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg R),
    mul_le_mul_of_nonneg_left hD h0]

/-- Bound any output row of the oscillator, for every signed time. -/
theorem amplitude (dk : ∀ t, HasDerivAt k (p t) t)
    (dp : ∀ t, HasDerivAt p (-v*k t+2*h*p t) t)
    (hh : |h| ≤ 3/10) (hv : 13/10 ≤ v) (hv' : v ≤ 8/5)
    (hk : |k 0| ≤ 8/5*R) (hp : |p 0| ≤ 8/5*R)
    (hb : b^2+2*h*b*c+v*c^2 ≤ v) (t : ℝ) :
    |b*k t+c*p t| ≤ 3*exp (h*t)*R := by
  have hR : 0 ≤ R := by linarith only [hk,abs_nonneg (k 0)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h2
  have gap : 0 < v-h^2 := by linarith only [hv,h2]
  have hpos : 0 ≤ action h v (k t) (p t) := by
    rw [show action h v (k t) (p t) =
      (v-h^2)*(k t)^2 + (p t - h*k t)^2 by unfold action; ring]
    positivity
  have ha := action_max hh hv hv' hk hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ gap
  calc
    _ ≤ (b^2+2*h*b*c+v*c^2) * action h v (k t) (p t) := by
      rw [← action_identity]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ v * action h v (k t) (p t) := mul_le_mul_of_nonneg_right hb hpos
    _ = exp (h*t)^2 * (v * action h v (k 0) (p 0)) := by
      rw [action_evolves dk dp t]
      ring
    _ ≤ exp (h*t)^2 * ((v-h^2)*(3*R)^2) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = _ := by ring

end LengthGrowth.RotatingFront.RealPlanes
