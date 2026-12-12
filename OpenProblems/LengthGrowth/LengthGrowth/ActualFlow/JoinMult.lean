import LengthGrowth.ActualFlow.JoinField
import LengthGrowth.ActualFlow.EdgeLinearTrace

/-! Real space-time coefficients act on the positive-time forcing space
and commute with its real projection. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

structure Mult (b : ℝ → ℝ → ℝ) (C : ℝ) where
  T : Forcing →L[ℂ] Forcing
  bound : ‖T‖ ≤ C
  formula : ∀ g : Forcing, ∀ᵐ t ∂half, ⇑(T g t) =ᵐ[half] fun x => (b t x : ℂ) * g t x
  real : ∀ g : Forcing, Edge.realLoad (T g) = T (Edge.realLoad g)

theorem mult (b : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry b)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ t x, |b t x| ≤ C) : Nonempty (Mult b C) := by
  obtain ⟨A, ha, hn, he⟩ := coeff_family (fun t x => (b t x : ℂ))
    (Complex.continuous_ofReal.comp hc) hC (fun t x => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hb t x)
  obtain ⟨T, ht, hT⟩ := family A ha hC hn
  refine ⟨T, ht, ?_, ?_⟩
  · intro g
    filter_upwards [hT g] with t h
    rw [h]
    exact he t (g t)
  · intro g
    apply Lp.ext
    filter_upwards [Edge.realLoad_ae (T g), hT (Edge.realLoad g), hT g,
      Edge.realLoad_ae g] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    apply Lp.ext
    filter_upwards [realH_ae (A t (g t)), he t (realH (g t)), he t (g t),
      realH_ae (g t)] with x h₅ h₆ h₇ h₈
    simp only [h₅, h₆, h₇, h₈, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.ofReal_mul]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mult

