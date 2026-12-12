import LengthGrowth.ActualFlow.CorrectorLinear
noncomputable section
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def columns (C : ℝ) (v₀ v₁ : X) : ℝ × ℝ →L[ℝ] X :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  a.smulRight v₀ + (b - C • a).smulRight v₁

theorem columns_apply (C : ℝ) (v₀ v₁ : X) (h : ℝ × ℝ) :
    columns C v₀ v₁ h = h.1 • v₀ + (h.2 - C*h.1) • v₁ := rfl

theorem invert_response (β : X →L[ℝ] ℝ × ℝ) {C : ℝ} {v₀ v₁ : X}
    (h₀ : β v₀ = (1,C)) (h₁ : β v₁ = (0,1)) :
    β.comp (columns C v₀ v₁) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply,columns_apply,map_add,map_smul,map_smul,h₀,h₁]
  ext <;> simp [smul_eq_mul]
  ring

theorem columns_norm (C : ℝ) (v₀ v₁ : X) :
    ‖columns C v₀ v₁‖ ≤ ‖v₀‖ + (1+|C|)*‖v₁‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [columns_apply]
  have e₀ : ‖h.1‖ ≤ ‖h‖ := le_max_left _ _
  have e₁ : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
  have e : ‖h.2-C*h.1‖ ≤ (1+|C|)*‖h‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Real.norm_eq_abs C]
    linarith only [e₁,mul_le_mul_of_nonneg_left e₀ (abs_nonneg C)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_right e₀ (norm_nonneg v₀))
    (mul_le_mul_of_nonneg_right e (norm_nonneg v₁))).trans_eq (by ring)

theorem columns_residual (L : X →L[ℝ] Y) (C : ℝ) (v₀ v₁ : X) :
    ‖L.comp (columns C v₀ v₁)‖ ≤ ‖L v₀‖ + (1+|C|)*‖L v₁‖ := by
  have e : L.comp (columns C v₀ v₁) = columns C (L v₀) (L v₁) := by
    apply ContinuousLinearMap.ext
    intro h
    rw [ContinuousLinearMap.comp_apply,columns_apply,columns_apply,map_add,map_smul,map_smul]
  rw [e]
  exact columns_norm _ _ _

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.invert_response
#print axioms LengthGrowth.RotatingFront.Corrector.columns_residual
