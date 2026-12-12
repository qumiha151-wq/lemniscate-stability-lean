import LengthGrowth.ActualFlow.RowsDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Removing an exponential weight in a time-dependent weak equation.
Only products against compactly supported tests need to be integrable. -/

open MeasureTheory
open scoped ContDiff

namespace LengthGrowth.RotatingFront.Rows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An L² function can be integrated against a compactly supported
continuous real-valued test. -/
theorem integrable_test {f : ℝ → E} (hf : MemLp f 2 volume) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => φ t • f t) volume :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hc

/-- Multiplication by exp(-ηt) removes the zeroth-order term ηv in the
distributional identity v' = b + ηv. No sign assumption on η is required. -/
theorem unweight_weak (η : ℝ) (b v : ℝ → E)
    (hb : MemLp b 2 volume) (hv : MemLp v 2 volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • v t) = -(∫ t, φ t • (b t + η • v t)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t, deriv φ t • (Real.exp (-η * t) • v t)) =
      -(∫ t, φ t • (Real.exp (-η * t) • b t)) := by
  let w : ℝ → ℝ := fun t => Real.exp (-η * t)
  have hwc : ContDiff ℝ ∞ w := (contDiff_const.mul contDiff_id).exp
  have hd (t : ℝ) : deriv (φ * w) t = deriv φ t * w t - (φ t * w t) * η := by
    have he : HasDerivAt w (w t * -η) t := by
      simpa only [w, mul_one] using ((hasDerivAt_id' t).const_mul (-η)).exp
    rw [(((hφ.differentiable (by simp)) t).hasDerivAt.mul he).deriv]
    ring
  have h1 := integrable_test hv ((hφ.continuous_deriv (by simp)).mul hwc.continuous)
    hc.deriv.mul_right
  have h2 := integrable_test (hv.const_smul η) (hφ.continuous.mul hwc.continuous) hc.mul_right
  have h3 := integrable_test hb (hφ.continuous.mul hwc.continuous) hc.mul_right
  have ht := hw (φ * w) (hφ.mul hwc) hc.mul_right
  simp only [hd, Pi.mul_apply, Pi.smul_apply, sub_smul, smul_add, mul_smul] at h1 h2 h3 ht
  rw [integral_sub h1 h2, integral_add h3 h2, sub_eq_add_neg, neg_add] at ht
  exact add_right_cancel ht

/-- Remove the time weight for the half-line graph domain, using its
zeroth coordinate as the state in H. -/
theorem unweight (A : D →L[ℂ] H) (η : ℝ) (g : ℝ → H) (u : ℝ → D)
    (hg : MemLp g 2 volume) (hu : MemLp u 2 volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • (u t).val 0) = -(∫ t, φ t • (g t + A (u t) + η • (u t).val 0)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t, deriv φ t • (Real.exp (-η * t) • (u t).val 0)) =
      -(∫ t, φ t • (Real.exp (-η * t) • (g t + A (u t)))) :=
  unweight_weak η (fun t => g t + A (u t)) (fun t => (u t).val 0)
    (hg.add (A.comp_memLp' hu)) ((coordL 0).comp_memLp' hu) hw φ hφ hc

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.unweight

