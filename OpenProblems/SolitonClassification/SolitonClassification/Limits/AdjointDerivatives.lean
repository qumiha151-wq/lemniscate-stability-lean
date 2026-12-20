import SolitonClassification.Limits.PhaseEvaluation

/-! # Primitives of the fluctuating field and of the two adjoint coefficients -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem H₁_d (x y : ℝ) :
    Diff (H₁ x y) (X₁ x y-(γ+(x^2-y^2)/3) • (1:Wave)) := by
  rw [H₁,pow_one]
  apply ((r_d.add (G_d.scale _)).sub (Uu_d.scale _)).replace
  apply wave_ext
  intro t
  simp only [X₁,R,W,L,at_sub,at_add,at_mul,at_scale,at_pow,at_1]
  linear_combination -(x^2/2)*oval_wave t

theorem H₂_d (x y : ℝ) :
    Diff (H₂ x y) (X₂ x y-(2*x*y/3) • (1:Wave)) := by
  rw [H₂,pow_zero,mul_one,pow_one]
  apply ((U_d.neg.add (Uu_d.scale _)).sub (G_d.scale _)).replace
  apply wave_ext
  intro t
  simp only [X₂,R,W,L,at_sub,at_add,at_mul,at_scale,at_pow,at_1,at_neg]
  linear_combination -(x*y/2)*oval_wave t

theorem H₃_d (x y : ℝ) :
    Diff (H₃ x y) (B₁ x y-(2*x/3) • (1:Wave)) := by
  rw [H₃,pow_one]
  apply ((G_d.scale _).sub (Uu_d.scale _)).replace
  apply wave_ext
  intro t
  simp only [B₁,at_sub,at_add,at_mul,at_scale,at_pow,at_1]
  ring

theorem H₄_d (x y : ℝ) :
    Diff (H₄ x y) (B₂ x y-(-2*y/3) • (1:Wave)) := by
  rw [H₄,pow_one]
  apply ((Uu_d.scale _).add (G_d.scale _)).replace
  apply wave_ext
  intro t
  simp only [B₂,R,L,at_sub,at_add,at_mul,at_scale,at_pow,at_1]
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.H₁_d
#print axioms ClosedSimilarity.Limits.Selected.H₂_d
#print axioms ClosedSimilarity.Limits.Selected.H₃_d
#print axioms ClosedSimilarity.Limits.Selected.H₄_d
