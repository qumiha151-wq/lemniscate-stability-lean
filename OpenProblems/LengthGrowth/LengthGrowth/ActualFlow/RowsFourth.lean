import LengthGrowth.ActualFlow.RowsEnergy

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

/-- Recover the missing even derivative from the equation. Grouping one copy
of the zeroth derivative with the spectral term saves a factor in the bound. -/
theorem fourth_estimate (z : ℂ) (d : D)
    (h₀ : (1+‖z‖)*‖d.val 0‖ ≤ 10*‖pencil (farL 0) z d‖)
    (h₀' : ‖d.val 0‖ ≤ 16/3*‖pencil (farL 0) z d‖)
    (h₂ : ‖d.val 2‖ ≤ 17*‖pencil (farL 0) z d‖) :
    ‖d.val 4‖ ≤ 60*‖pencil (farL 0) z d‖ := by
  let f := pencil (farL 0) z d
  have eqn : d.val 4 = f - z • d.val 0 - (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0 := by
    change d.val 4 = z • d.val 0 - (-d.val 4 - (5/2:ℂ) • d.val 2 -
      (2:ℂ) • d.val 0 - ((0:ℝ):ℂ) • d.val 1) - z • d.val 0 -
      (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0
    rw [Complex.ofReal_zero,zero_smul]
    abel
  have bound : ‖d.val 4‖ ≤ ‖f‖ + ‖z • d.val 0‖ + ‖(5/2:ℂ) • d.val 2‖ + ‖(2:ℂ) • d.val 0‖ := by
    rw [eqn]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  rw [norm_smul,norm_smul,norm_smul,show ‖(5/2:ℂ)‖ = 5/2 by simp,
    show ‖(2:ℂ)‖ = 2 by simp] at bound
  unfold f at bound
  linarith only [bound,h₀,h₀',h₂,norm_nonneg (pencil (farL 0) z d)]

/-- The domain norm is the maximum of the five L² norms, including both
odd derivatives. The third follows by interpolation between orders 2 and 4. -/
theorem full_estimate (z : ℂ) (d : D) (ibp : IBP d)
    (h₀ : (1+‖z‖)*‖d.val 0‖ ≤ 10*‖pencil (farL 0) z d‖)
    (h₀' : ‖d.val 0‖ ≤ 16/3*‖pencil (farL 0) z d‖)
    (h₁ : ‖d.val 1‖ ≤ 61/10*‖pencil (farL 0) z d‖)
    (h₂ : ‖d.val 2‖ ≤ 17*‖pencil (farL 0) z d‖) :
    ‖d‖ ≤ 60*‖pencil (farL 0) z d‖ := by
  have nn := norm_nonneg (pencil (farL 0) z d)
  have h₄ := fourth_estimate z d h₀ h₀' h₂
  have h₂' : ‖d.val 2‖ ≤ 60*‖pencil (farL 0) z d‖ := by linarith only [nn,h₂]
  have h₃ : ‖d.val 3‖ ≤ 60*‖pencil (farL 0) z d‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [sq (60 * _)]
    exact (third_estimate d ibp).trans
      (mul_le_mul h₂' h₄ (norm_nonneg _) (by positivity))
  change ‖d.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖d.val 0‖ ≤ _
    linarith only [nn,h₀']
  · change ‖d.val 1‖ ≤ _
    linarith only [nn,h₁]
  · exact h₂'
  · exact h₃
  · exact h₄

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.full_estimate
