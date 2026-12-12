import LengthGrowth.ActualFlow.RealPlaneEnergy

/-! Four coordinates of the oscillatory plane are controlled by a single action. -/
noncomputable section
open Real Set MeasureTheory
namespace LengthGrowth.RotatingFront.RealPlanes

theorem four_bounds {k p : ℝ → ℝ} {h v R b c : ℝ}
    (dk : ∀ t, HasDerivAt k (p t) t)
    (dp : ∀ t, HasDerivAt p (-v*k t+2*h*p t) t)
    (hh : |h| ≤ 3/10) (hv : 13/10 ≤ v) (hv' : v ≤ 8/5)
    (hk : |k 0| ≤ 8/5*R) (hp : |p 0| ≤ 8/5*R)
    (hb : |b| ≤ 9/10) (hc : 0 ≤ c) (hc' : c ≤ 11/20) (hs : h*b ≤ 0) (t : ℝ) :
    |k t| ≤ 3*exp (h*t)*R ∧ |p t| ≤ 3*exp (h*t)*R ∧
    |(3/2-v)*k t+2*h*p t| ≤ 3*exp (h*t)*R ∧
    |b*k t+c*p t| ≤ 3*exp (h*t)*R := by
  have hf : (3/2-v)^2+2*h*(3/2-v)*(2*h)+v*(2*h)^2 ≤ v := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h2
    have hi := mul_nonneg (show 0 ≤ v-13/10 by linarith) (show 0 ≤ 8/5-v by linarith)
    linarith only [hv,h2,hi] -- polynomial cancellation
  have hg : b^2+2*h*b*c+v*c^2 ≤ v := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h2
    have h3 := pow_le_pow_left₀ hc hc' 2
    linarith only [h2,mul_le_mul hv' h3 (sq_nonneg _) (by norm_num),
      mul_nonpos_of_nonpos_of_nonneg hs hc,hv]
  refine ⟨?_,?_,amplitude dk dp hh hv hv' hk hp hf t,amplitude dk dp hh hv hv' hk hp hg t⟩
  · simpa only [one_mul,zero_mul,add_zero] using
      (amplitude (b := 1) (c := 0) dk dp hh hv hv' hk hp (by linarith) t)
  · simpa only [one_mul,zero_mul,zero_add] using
      (amplitude (b := 0) (c := 1) dk dp hh hv hv' hk hp (by simp) t)

end LengthGrowth.RotatingFront.RealPlanes
