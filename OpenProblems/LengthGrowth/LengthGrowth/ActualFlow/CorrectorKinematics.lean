import LengthGrowth.ActualFlow.CorrectorTransport

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

def spaceTerm (w : ℝ → ℝ) (R ω : ℝ) (n : ℕ) (t x : ℝ) :=
  iteratedDeriv n (transported w R ω t) x

def timeTerm (w : ℝ → ℝ) (R ω t x : ℝ) :=
  deriv (fun u => transported w R ω u x) t

def driftTerm (w g : ℝ → ℝ) (R ω t x : ℝ) :=
  movingError w R ω (g t) t x

variable {w g : ℝ → ℝ} {ω B : ℝ}

theorem space_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) (n : ℕ) (hn : n ≤ 4) :
    Continuous (Function.uncurry (spaceTerm w R ω n)) := by
  have hc := hw.continuous_iteratedDeriv n (by exact_mod_cast hn)
  change Continuous (fun p : ℝ × ℝ => spaceTerm w R ω n p.1 p.2)
  simp only [spaceTerm,transported_jet]
  fun_prop

theorem time_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) :
    Continuous (Function.uncurry (timeTerm w R ω)) := by
  have hc := hw.continuous
  have hd := hw.continuous_deriv (by norm_num)
  change Continuous (fun p : ℝ × ℝ => timeTerm w R ω p.1 p.2)
  simp only [timeTerm,fun t x => (transported_time w hw R ω t x).deriv]
  fun_prop

theorem drift_cont (R ω : ℝ) (hw : ContDiff ℝ 4 w) (hg : Continuous g) :
    Continuous (Function.uncurry (driftTerm w g R ω)) := by
  have hc := hw.continuous
  have hd := hw.continuous_deriv (by norm_num)
  have h₂ := hw.continuous_iteratedDeriv 2 (by norm_num)
  have h₄ := hw.continuous_iteratedDeriv 4 (by norm_num)
  change Continuous (fun p : ℝ × ℝ => driftTerm w g R ω p.1 p.2)
  simp only [driftTerm,transport w hw,residual]
  fun_prop

theorem space_bound (R ω : ℝ) (hb : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ B)
    (n : ℕ) (hn : n ≤ 4) (t x : ℝ) :
    |spaceTerm w R ω n t x| ≤ Real.exp (-t/2)*B := by
  rw [spaceTerm,transported_jet,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left (hb _ _ hn) (Real.exp_pos _).le

theorem time_bound (R : ℝ) (hw : ContDiff ℝ 4 w) (hω : 0 ≤ ω) (hu : ω ≤ 1)
    (hb : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ B) (t x : ℝ) :
    |timeTerm w R ω t x| ≤ Real.exp (-t/2)*(2*B) := by
  rw [timeTerm,(transported_time w hw R ω t x).deriv,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h₀ := hb (R+ω*t-x) 0 (by decide)
  have h₁ := hb (R+ω*t-x) 1 (by decide)
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one] at h₁
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hω,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have m := (mul_le_of_le_one_left (abs_nonneg (deriv w (R+ω*t-x))) hu).trans h₁
  linarith only [m,h₀,abs_nonneg (w (R+ω*t-x))]

end LengthGrowth.RotatingFront.Corrector
#print axioms LengthGrowth.RotatingFront.Corrector.space_cont
#print axioms LengthGrowth.RotatingFront.Corrector.time_cont
#print axioms LengthGrowth.RotatingFront.Corrector.drift_cont
#print axioms LengthGrowth.RotatingFront.Corrector.space_bound
#print axioms LengthGrowth.RotatingFront.Corrector.time_bound
