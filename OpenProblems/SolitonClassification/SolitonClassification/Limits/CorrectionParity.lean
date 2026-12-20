import SolitonClassification.Limits.QuadraticIdentification

/-! # Reflection fixes the real correction and reverses the imaginary correction at x zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem rho_f₁ (x y : ℝ) : reflect (f₁ (-x) y)=f₁ x y := by
  have a : reflect A= -A := by
    rw [A,map_sub,map_smul,map_smul,reflect_G,reflect_r,smul_neg,smul_neg];abel
  have b : reflect B=B := by
    rw [B,map_sub,map_smul,map_smul,reflected_mul,reflect_U,reflect_u]
  rw [f₁,f₁,map_add,map_smul,map_smul,a,b,neg_smul,smul_neg,neg_neg]

theorem rho_g₁ (x y : ℝ) : reflect (g₁ (-x) y)= -g₁ x y := by
  have a : reflect C=C := by
    rw [C,map_add,map_smul,map_smul,reflected_mul,reflect_U,reflect_u]
  have b : reflect E= -E := by
    rw [E,map_sub,map_smul,map_smul,reflect_G,reflect_r,smul_neg,smul_neg];abel
  rw [g₁,g₁,map_add,map_smul,map_smul,a,b,neg_smul,smul_neg];abel

def f₂ := realSource.correction.val
def g₂ := imagSource.correction.val

theorem rho_f₂ (x y : ℝ) : reflect (f₂ (-x) y)=f₂ x y := by
  have e : reflect (realSource.val (-x) y)= -realSource.val x y := by
    simp only [Quad.val,realSource,map_add,map_smul,neg_sq,neg_mul,neg_smul,map_neg,
      odd_reflect,even_reflect,smul_neg]
    abel
  rw [f₂,Quad.correction_val,Quad.correction_val,map_neg,integral_reflect,e,integral_neg,neg_neg]

theorem rho_g₂ (x y : ℝ) : reflect (g₂ (-x) y)= -g₂ x y := by
  have e : reflect (imagSource.val (-x) y)=imagSource.val x y := by
    simp only [Quad.val,imagSource,map_add,map_smul,neg_sq,neg_mul,neg_smul,map_neg,
      odd_reflect,even_reflect,smul_neg,neg_neg]
  rw [g₂,Quad.correction_val,Quad.correction_val,map_neg,integral_reflect,e]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.rho_f₁
#print axioms ClosedSimilarity.Limits.Selected.rho_g₁
#print axioms ClosedSimilarity.Limits.Selected.rho_f₂
#print axioms ClosedSimilarity.Limits.Selected.rho_g₂
