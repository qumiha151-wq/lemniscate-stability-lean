import LengthGrowth.ActualFlow.CorrectorKinematics
import LengthGrowth.ActualFlow.CorrectorNorm
import LengthGrowth.ActualFlow.CorrectorMain

/-! A second transported profile with mass decay exp(-2t). The zero-order
term of the far operator cancels the time derivative of the amplitude. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

def fast (w : ℝ → ℝ) (R ω t x : ℝ) := Real.exp (-2*t)*w (R+ω*t-x)

def fastSpace (w : ℝ → ℝ) (R ω : ℝ) (n : ℕ) (t x : ℝ) :=
  iteratedDeriv n (fast w R ω t) x

def fastTime (w : ℝ → ℝ) (R ω t x : ℝ) :=
  deriv (fun u => fast w R ω u x) t

def fastDrift (w g : ℝ → ℝ) (R ω t x : ℝ) :=
  fastTime w R ω t x + fastSpace w R ω 4 t x + 5/2 * fastSpace w R ω 2 t x +
  2 * fast w R ω t x - g t * deriv (fast w R ω t) x

theorem fast_jet (w : ℝ → ℝ) (R ω t x : ℝ) (n : ℕ) :
    iteratedDeriv n (fast w R ω t) x =
      Real.exp (-2*t) * ((-1:ℝ)^n * iteratedDeriv n w (R+ω*t-x)) := by
  unfold fast
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_sub,smul_eq_mul]

theorem fast_time (w : ℝ → ℝ) (hw : ContDiff ℝ 4 w) (R ω t x : ℝ) :
    fastTime w R ω t x =
      Real.exp (-2*t) * (ω * deriv w (R+ω*t-x) - 2*w (R+ω*t-x)) := by
  have ds : HasDerivAt (fun u : ℝ => R+ω*u-x) ω t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul ω).const_add R).sub_const x
  have de := ((hasDerivAt_id' t).const_mul (-2)).exp
  have dw := (hw.differentiable (by norm_num) (R+ω*t-x)).hasDerivAt.comp t ds
  exact ((de.mul dw).congr_deriv (by simp only [Function.comp_apply]; ring)).deriv

theorem fast_transport (w g : ℝ → ℝ) (hw : ContDiff ℝ 4 w) (R ω t x : ℝ) :
    fastDrift w g R ω t x =
      Real.exp (-2*t) * (iteratedDeriv 4 w (R+ω*t-x) +
        5/2 * iteratedDeriv 2 w (R+ω*t-x) + (ω+g t) * deriv w (R+ω*t-x)) := by
  have dx := fast_jet w R ω t x 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at dx
  rw [fastDrift,fast_time w hw,fastSpace,fastSpace,fast_jet,fast_jet,dx,fast]
  ring

variable {w g : ℝ → ℝ} {R ω η M : ℝ}

theorem fast_space_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) (n : ℕ) (hn : n ≤ 4) :
    Continuous (Function.uncurry (fastSpace w R ω n)) := by
  have hc := hw.continuous_iteratedDeriv n (by exact_mod_cast hn)
  change Continuous (fun p : ℝ × ℝ => fastSpace w R ω n p.1 p.2)
  simp only [fastSpace,fast_jet]
  fun_prop

theorem fast_time_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) :
    Continuous (Function.uncurry (fastTime w R ω)) := by
  have hc := hw.continuous
  have hd := hw.continuous_deriv (by norm_num)
  change Continuous (fun p : ℝ × ℝ => fastTime w R ω p.1 p.2)
  simp only [fast_time w hw]
  fun_prop

theorem fast_drift_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) (hg : Continuous g) :
    Continuous (Function.uncurry (fastDrift w g R ω)) := by
  have hd := hw.continuous_deriv (by norm_num)
  have h₂ := hw.continuous_iteratedDeriv 2 (by norm_num)
  have h₄ := hw.continuous_iteratedDeriv 4 (by norm_num)
  change Continuous (fun p : ℝ × ℝ => fastDrift w g R ω p.1 p.2)
  simp only [fast_transport w g hw]
  fun_prop

private theorem fast_bound {t a b : ℝ} (ht : 0 ≤ t) (hab : |a| ≤ b) :
    |Real.exp (-2*t)*a| ≤ Real.exp (-t/2)*b := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hab (abs_nonneg _) (Real.exp_pos _).le

theorem fast_space_cost (hw : ContDiff ℝ 4 w) (hR : 1 ≤ R)
    (hω : 0 ≤ ω) (hu : ω ≤ 1) (hη : η ≤ 1/8)
    (hb : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ M*R⁻¹)
    (n : ℕ) (hn : n ≤ 4) : Cost (fastSpace w R ω n) R ω η (8*M^2/R) := by
  have hp := zero_lt_one.trans_le hR
  have he (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      |fastSpace w R ω n t x| ≤ Real.exp (-t/2)*(M*R⁻¹) := by
    rw [fastSpace,fast_jet]
    apply fast_bound ht
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hb _ _ hn
  obtain ⟨hi,h⟩ := energy_bound (fast_space_cont R ω hw n hn) hR hω hu hη he
  exact ⟨hi,h.trans_eq (by field_simp)⟩

theorem fast_time_cost (hw : ContDiff ℝ 4 w) (hR : 1 ≤ R)
    (hω : 0 ≤ ω) (hu : ω ≤ 1) (hη : η ≤ 1/8)
    (hb : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ M*R⁻¹) :
    Cost (fastTime w R ω) R ω η (72*M^2/R) := by
  have hp := zero_lt_one.trans_le hR
  have he (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      |fastTime w R ω t x| ≤ Real.exp (-t/2)*(3*M*R⁻¹) := by
    rw [fast_time w hw]
    apply fast_bound ht
    have h₀ := hb (R+ω*t-x) 0 (by decide)
    have h₁ := hb (R+ω*t-x) 1 (by decide)
    rw [iteratedDeriv_zero] at h₀
    rw [iteratedDeriv_one] at h₁
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hω,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have m := (mul_le_of_le_one_left (abs_nonneg (deriv w (R+ω*t-x))) hu).trans h₁
    linarith only [m,h₀]
  obtain ⟨hi,h⟩ := energy_bound (fast_time_cont R ω hw) hR hω hu hη he
  exact ⟨hi,h.trans_eq (by field_simp; ring)⟩

theorem fast_drift_cost (hw : ContDiff ℝ 4 w) (hR : 1 ≤ R)
    (hω : 0 ≤ ω) (hu : ω ≤ 1) (hη : η ≤ 1/8)
    (hb : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ M*R⁻¹)
    (hd : ∀ y : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 4 → |iteratedDeriv n w y| ≤ M*(R⁻¹)^2)
    (hg : Continuous g) (he : ∀ t : ℝ, 0 ≤ t → |ω+g t| ≤ R⁻¹) :
    Cost (fastDrift w g R ω) R ω η (200*M^2/R^3) := by
  have hp := zero_lt_one.trans_le hR
  have hpoint (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      |fastDrift w g R ω t x| ≤ Real.exp (-t/2)*(5*M*(R⁻¹)^2) := by
    rw [fast_transport w g hw]
    apply fast_bound ht
    let y := R+ω*t-x
    have h₁ := hb y 1 (by decide)
    rw [iteratedDeriv_one] at h₁
    have h₂ := hd y 2 (by decide) (by decide)
    have h₄ := hd y 4 (by decide) le_rfl
    have m := mul_le_mul (he t ht) h₁ (abs_nonneg _) (inv_nonneg.mpr hp.le)
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5/2),abs_mul]
    unfold y at h₂ h₄ m
    linarith only [m,h₂,h₄,(abs_nonneg _).trans h₄]
  obtain ⟨hi,h⟩ := energy_bound (fast_drift_cont R ω hw hg) hR hω hu hη hpoint
  exact ⟨hi,h.trans_eq (by field_simp; ring)⟩

end LengthGrowth.RotatingFront.Corrector
#print axioms LengthGrowth.RotatingFront.Corrector.fast_jet
#print axioms LengthGrowth.RotatingFront.Corrector.fast_space_cost
#print axioms LengthGrowth.RotatingFront.Corrector.fast_time_cost
#print axioms LengthGrowth.RotatingFront.Corrector.fast_drift_cost
