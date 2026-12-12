import LengthGrowth.ActualFlow.CorrectorTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The reversed, transported correction has unit initial response.
It and all its spatial derivatives vanish near the moving endpoints. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Corrector

theorem initial_response {w : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ y : ℝ, y < R/4 ∨ R/2 < y → w y = 0)
    (hi : ∀ C : ℝ, (∫ y in (0:ℝ)..R, (C - Real.cos y) * w y) = 1)
    (c : ℝ → ℝ) (C ω : ℝ)
    (hc : ∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) :
    (∫ x in (0:ℝ)..R, c x * transported w R ω 0 x) = 1 := by
  let F := fun y => (C - Real.cos y) * w y
  calc
    _ = ∫ x in (0:ℝ)..R, F (R-x) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (zero_le_one.trans hR)]
      intro x _
      simp only [transported, neg_zero, zero_div, Real.exp_zero, mul_zero, add_zero, one_mul, F]
      by_cases hx : x ∈ Icc (R/2) (3*R/4)
      · rw [hc x hx]
      · have hy : R-x < R/4 ∨ R/2 < R-x := by
          by_contra! h
          exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [hs _ hy, mul_zero, mul_zero]
    _ = 1 := by
      rw [intervalIntegral.integral_comp_sub_left F R, sub_self, sub_zero]
      exact hi C

theorem quiet {w : ℝ → ℝ} {R ω : ℝ} (hR : 1 ≤ R)
    (hs : ∀ y : ℝ, y < R/4 ∨ R/2 < y → w =ᶠ[𝓝 y] 0)
    (hω : 0 ≤ ω) (t : ℝ) (ht : 0 ≤ t) (x : ℝ)
    (hx : x ≤ (R+ω*t)/4 ∨ R+ω*t ≤ x) (n : ℕ) :
    iteratedDeriv n (transported w R ω t) x = 0 := by
  have hy : R+ω*t-x < R/4 ∨ R/2 < R+ω*t-x := by
    rcases hx with hx | hx
    · right
      linarith [mul_nonneg hω ht]
    · left
      linarith
  rw [transported_jet, (hs _ hy).iteratedDeriv_eq n, iteratedDeriv_const_zero,
    mul_zero, mul_zero]

#print axioms initial_response
#print axioms quiet

end LengthGrowth.RotatingFront.Corrector
