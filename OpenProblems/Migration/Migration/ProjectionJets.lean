import Migration.ProjectedAngleError

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle
open GeometricRate

def reciprocal (g : ℂ) (p : ℝ) := (residual g p)⁻¹

private theorem residual_ne_zero {g : ℂ} (small : ‖g‖ < 1) (p : ℝ) : residual g p ≠ 0 := by
  intro h
  have r := residual_pos small p
  simp [h] at r

theorem residual_derivative (g : ℂ) (p : ℝ) :
    HasDerivAt (residual g) (Complex.I * (1 - residual g p)) p := by
  have e := ((hasDerivAt_id p).neg.ofReal_comp.mul_const Complex.I).cexp
  apply ((e.const_mul g).const_sub 1).congr_deriv
  simp only [id_eq, Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_one, residual, direction]
  ring

theorem residual_log_derivative {g : ℂ} (small : ‖g‖ < 1) (p : ℝ) :
    HasDerivAt (fun t => Complex.log (residual g t)) (Complex.I * (reciprocal g p - 1)) p := by
  apply ((residual_derivative g p).clog_real (Or.inl (residual_pos small p))).congr_deriv
  unfold reciprocal
  field_simp [residual_ne_zero small p]

theorem reciprocal_derivative {g : ℂ} (small : ‖g‖ < 1) (p : ℝ) :
    HasDerivAt (reciprocal g) (-Complex.I * reciprocal g p * (reciprocal g p - 1)) p := by
  have d := (residual_log_derivative small p).neg.cexp
  have eq (s : ℝ) : Complex.exp (-Complex.log (residual g s)) = reciprocal g s := by
    rw [Complex.exp_neg,Complex.exp_log (residual_ne_zero small s)]
    rfl
  change HasDerivAt (fun s => Complex.exp (-Complex.log (residual g s))) _ p at d
  simp only [Pi.neg_apply,eq] at d
  apply d.congr_deriv
  ring

theorem corrected_derivative {g : ℂ} (small : ‖g‖ < 1) (p : ℝ) :
    HasDerivAt (corrected g) (reciprocal g p).re p := by
  have im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p (residual_log_derivative small p)
  change HasDerivAt (fun t => t + (residual g t).arg) _ p
  simpa [Pi.add_def,Function.comp_def,Complex.log_im,Complex.mul_im] using (hasDerivAt_id p).add im

/-- The derivative of an inverse arclength density with respect to the raw angle. -/
def inverseDensity (r : ℝ) (g : ℂ) (p : ℝ) := r * Real.exp (-(Complex.log (residual g p)).re)

theorem inverseDensity_eq {g : ℂ} (small : ‖g‖ < 1) (r p : ℝ) :
    inverseDensity r g p = r / ‖residual g p‖ := by
  rw [inverseDensity,Complex.log_re,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (residual_ne_zero small p))]
  rfl

theorem inverseDensity_derivative {g : ℂ} (small : ‖g‖ < 1) (r p : ℝ) :
    HasDerivAt (inverseDensity r g) (inverseDensity r g p * (reciprocal g p).im) p := by
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p (residual_log_derivative small p)
  apply (re.neg.exp.const_mul r).congr_deriv
  simp [inverseDensity,Complex.mul_re,mul_assoc]

theorem reciprocal_offset {g : ℂ} (small : ‖g‖ < 1) (p : ℝ) :
    ‖reciprocal g p - 1‖ ≤ ‖g‖ / (1 - ‖g‖) := by
  have n : ‖1 - residual g p‖ = ‖g‖ := by simp [residual,unit_direction]
  have lb : 1 - ‖g‖ ≤ ‖residual g p‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - residual g p)
    simpa [n] using h
  have e : reciprocal g p - 1 = (1 - residual g p) / residual g p := by
    unfold reciprocal
    field_simp [residual_ne_zero small p]
  rw [e,norm_div,n]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr small) lb

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.inverseDensity_derivative
