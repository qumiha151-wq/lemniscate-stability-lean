import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Analytic.Basic

noncomputable section
open Complex Metric Set MeasureTheory
namespace ClosedSimilarity.ComplexStress

/-- The height of the complex turning angle on either vertical radius, in
terms of the real part of holomorphically continued curvature. -/
theorem vertical_turn_integral {t y R : ℝ} {θ f : ℂ → ℂ} (hy : |y| < R)
    (cf : ContinuousOn f (ball (t:ℂ) R)) (zero : θ (t:ℂ) = 0)
    (dθ : ∀z ∈ ball (t:ℂ) R, HasDerivAt θ (f z) z) :
    (θ (⟨t,y⟩ : ℂ)).im = ∫ u in (0:ℝ)..y, (f (⟨t,u⟩:ℂ)).re := by
  let γ := fun x : ℝ => (t:ℂ) + (x:ℂ) * I
  have repr (x : ℝ) : γ x = (⟨t,x⟩:ℂ) := by apply Complex.ext <;> simp [γ]
  have inner (x : ℝ) (hx : x ∈ uIcc 0 y) : γ x ∈ ball (t:ℂ) R := by
    have hxy : |x| ≤ |y| := by
      rcases le_total 0 y with h|h
      · rw [uIcc_of_le h] at hx
        simpa [abs_of_nonneg hx.1,abs_of_nonneg h] using hx.2
      · rw [uIcc_of_ge h] at hx
        simpa [abs_of_nonpos hx.2,abs_of_nonpos h] using neg_le_neg hx.1
    simpa [γ,mem_ball,dist_eq_norm,Complex.norm_real] using hxy.trans_lt hy
  have dγ (x : ℝ) : HasDerivAt γ I x := by
    have dx : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using (dx.mul_const I).const_add (t:ℂ)
  have grad (x : ℝ) (hx : x ∈ uIcc 0 y) :
      HasDerivAt (fun s => (θ (γ s)).im) (f (γ x)).re x := by
    have dg := (dθ _ (inner x hx)).comp x (dγ x)
    have di := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x dg
    exact di.congr_deriv (by change (f (γ x) * I).im = _; simp)
  have reg : ContinuousOn (fun x => (f (γ x)).re) (uIcc 0 y) := by
    intro x hx
    exact continuous_re.continuousAt.comp_continuousWithinAt <|
      (cf _ (inner x hx)).comp (dγ x).continuousAt.continuousWithinAt inner
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt grad reg.intervalIntegrable
  simpa only [repr,show (⟨t,(0:ℝ)⟩:ℂ) = (t:ℂ) from rfl,zero,zero_im,sub_zero] using eq.symm

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.vertical_turn_integral
