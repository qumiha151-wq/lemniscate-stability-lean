import LengthGrowth.ActualFlow.RowsResolvent

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

/-- The pairs for which one of the two boundary traces vanishes. -/
def IBP (d : D) : Prop :=
  ∀ i j : Fin 4, i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2 →
    inner ℂ (d.val i.succ) (d.val j.castSucc) =
    -inner ℂ (d.val i.castSucc) (d.val j.succ)

private theorem self_inner (x : H) : inner ℂ x x = (‖x‖ : ℂ)^2 :=
  inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x

/-- Exact completion of the square for the constant-coefficient pencil. -/
theorem energy_identity (z : ℂ) (d : D) (ibp : IBP d) :
    inner ℂ (d.val 0) (pencil (farL 0) z d) =
      (z+7/16) * (‖d.val 0‖ : ℂ)^2 +
        (‖d.val 2 + (5/4 : ℂ) • d.val 0‖ : ℂ)^2 := by
  have a : inner ℂ (d.val 1) (d.val 1) = -inner ℂ (d.val 0) (d.val 2) :=
    ibp 0 1 (by decide)
  have b : inner ℂ (d.val 2) (d.val 0) = -inner ℂ (d.val 1) (d.val 1) :=
    ibp 1 0 (by decide)
  have c : inner ℂ (d.val 1) (d.val 3) = -inner ℂ (d.val 0) (d.val 4) :=
    ibp 0 3 (by decide)
  have e : inner ℂ (d.val 2) (d.val 2) = -inner ℂ (d.val 1) (d.val 3) :=
    ibp 1 2 (by decide)
  rw [a,neg_neg] at b
  rw [c,neg_neg] at e
  change inner ℂ (d.val 0) (z • d.val 0 -
    (-d.val 4 - (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0 - ((0:ℝ):ℂ) • d.val 1)) = _
  rw [← self_inner (d.val 0),← self_inner (d.val 2 + (5/4:ℂ) • d.val 0)]
  simp only [inner_sub_right,inner_neg_right,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,b,e,Complex.ofReal_zero,map_div₀,map_ofNat]
  ring

private theorem interpolation {x y z : H}
    (h : inner ℂ y y = -inner ℂ x z) : ‖y‖^2 ≤ ‖x‖ * ‖z‖ := by
  have he := norm_inner_le_norm (𝕜:=ℂ) x z
  rw [← norm_neg,← h,self_inner,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_norm] at he
  exact he

theorem first_estimate (d : D) (ibp : IBP d) :
    ‖d.val 1‖^2 ≤ 5/4 * ‖d.val 0‖^2 +
      ‖d.val 0‖ * ‖d.val 2 + (5/4 : ℂ) • d.val 0‖ := by
  have h₂ := norm_sub_le (d.val 2 + (5/4:ℂ) • d.val 0) ((5/4:ℂ) • d.val 0)
  rw [add_sub_cancel_right,norm_smul] at h₂
  have hn : ‖(5/4:ℂ)‖ = 5/4 := by simp
  rw [hn] at h₂
  calc
    _ ≤ ‖d.val 0‖ * ‖d.val 2‖ := interpolation (ibp 0 1 (by decide))
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ (norm_nonneg (d.val 0))).trans (by
      exact le_of_eq (by ring))

theorem third_estimate (d : D) (ibp : IBP d) :
    ‖d.val 3‖^2 ≤ ‖d.val 2‖ * ‖d.val 4‖ :=
  interpolation (ibp 2 3 (by decide))

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.energy_identity
#print axioms LengthGrowth.RotatingFront.Rows.first_estimate
#print axioms LengthGrowth.RotatingFront.Rows.third_estimate
