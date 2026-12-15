import Migration.SeedMean

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {q : ℝ → ℝ} {P : ℝ → ℂ} {a b x : ℝ}

theorem Fits.near (h : Fits q P) (hx : x ∈ Icc 0 period) (ha : |a| ≤ 1/10^5) :
    ‖seedDir q a x - P x‖ ≤ 1/10^4 := by
  have e : ‖P x‖ ≤ 2 := by
    have u := norm_sub_norm_le (P x) (direction (q x))
    rw [norm_sub_rev,ProjectedAngle.unit_direction] at u
    linarith only [u,h.close hx]
  have s : ‖shift P x‖ ≤ 2 := by
    rw [shift,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_sin_le_one _) e (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P x+(a:ℂ)*shift P x) _).trans ?_
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (h.linear ha hx) (mul_le_mul ha s (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem Fits.secant (h : Fits q P) (hx : x ∈ Icc 0 period)
    (ha : |a| ≤ 1/10^5) (hb : |b| ≤ 1/10^5) :
    ‖(seedDir q a x - (a:ℂ)*shift P x) - (seedDir q b x - (b:ℂ)*shift P x)‖ ≤
      1/10^4 * |a-b| := by
  have d (t : ℝ) : HasDerivAt (fun u => seedDir q u x - (u:ℂ)*shift P x)
      (-Complex.I*(Real.sin x:ℂ)*(seedDir q t x-P x)) t := by
    have e := ((hasDerivAt_id' t).mul_const (Real.sin x)).const_sub (q x)
    apply (((e.ofReal_comp.mul_const Complex.I).cexp).sub
      ((hasDerivAt_id' t).ofReal_comp.mul_const (shift P x))).congr_deriv
    simp only [seedDir,direction,perturb,shift]
    push_cast
    ring
  have bound (t : ℝ) (ht : t ∈ Icc (-(1/10^5)) (1/10^5)) :
      ‖-Complex.I*(Real.sin x:ℂ)*(seedDir q t x-P x)‖ ≤ 1/10^4 := by
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_sin_le_one _) (h.near hx (abs_le.mpr ht))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(1/10^5:ℝ)) (1/10^5)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (d t).hasDerivWithinAt) bound (abs_le.mp hb) (abs_le.mp ha)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.near
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.secant
