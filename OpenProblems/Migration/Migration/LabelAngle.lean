import Migration.SquareClock
import Migration.ProjectionJets

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate ProjectedAngle
set_option backward.isDefEq.respectTransparency false

/-- The closure correction stays in the right-half-plane branch jointly
in both the path parameter and the label. -/
theorem corrected_joint {f : ℝ → ℝ → ℝ} {g : ℝ → ℂ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sg : ContDiff ℝ ∞ g)
    (small : ∀ s, ‖g s‖ < 1) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => corrected (g z.1) (f z.1 z.2)) := by
  let U := fun z : ℝ × ℝ => residual (g z.1) (f z.1 z.2)
  have h : ContDiff ℝ ∞ U :=
    contDiff_const.sub ((sg.comp contDiff_fst).mul
      (((Complex.ofRealCLM.contDiff.comp sf.neg).mul contDiff_const).cexp))
  have d : ContDiff ℝ ∞ (fun z => (U z).arg) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have b : U z ∈ Complex.slitPlane := Or.inl (residual_pos (small z.1) _)
    have l := ((Complex.contDiffAt_log (n:=∞) b).restrict_scalars ℝ).comp z h.contDiffAt
    have i := Complex.imCLM.contDiff.contDiffAt.comp z l
    change ContDiffAt ℝ ∞ (fun y => (Complex.log (U y)).im) z at i
    simpa only [Complex.log_im] using i
  exact sf.add d

private theorem residual_size (g : ℂ) (p : ℝ) : ‖direction p - g‖ = ‖residual g p‖ := by
  have e : direction p * direction (-p) = 1 := by
    rw [direction,direction,← Complex.exp_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,
      Complex.exp_zero]
  calc
    _ = ‖direction p * residual g p‖ := by
      congr 1
      rw [ProjectedAngle.residual,mul_sub,mul_one,mul_left_comm (direction p) g,e,mul_one]
    _ = _ := by rw [norm_mul,unit_direction,one_mul]

/-- The derivative of the projected angle is a real projection of the
reciprocal residual. Its cost is absorbed by the projected tangent length. -/
theorem corrected_slope {f : ℝ → ℝ} {g : ℂ} (sf : ContDiff ℝ ∞ f) (small : ‖g‖ < 1)
    (x : ℝ) : |deriv (corrected g ∘ f) x| * ‖direction (f x)-g‖ ≤ |deriv f x| := by
  have nz : residual g (f x) ≠ 0 := by
    intro eq
    have a := residual_pos small (f x)
    simp [eq] at a
  have d := (corrected_derivative small (f x)).comp x
    ((sf.differentiable (by simp) x).hasDerivAt)
  rw [d.deriv,abs_mul,residual_size]
  calc
    _ ≤ ‖reciprocal g (f x)‖ * |deriv f x| * ‖residual g (f x)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by
      rw [reciprocal,norm_inv,mul_right_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz),one_mul]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.corrected_joint
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.corrected_slope
