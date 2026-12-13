import Migration.LabelFinal
import Migration.ContinuationDriftPoint

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate Flow

/-- Integration after a unitary change of frame. There is no factor
depending on the size or total variation of the angular velocity. -/
theorem factor_transport {q : ℝ → ℝ} {W : ℝ → ℂ} {e₀ e₁ : ℝ}
    (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ e₀)
    (err : ∀ x ∈ Icc 0 period, ‖deriv W x - (((deriv q x : ℝ) : ℂ)*Complex.I)*W x‖ ≤ e₁)
    (x : ℝ) (hx : x ∈ Icc 0 period) : ‖W x - direction (q x)‖ ≤ e₀ + period*e₁ := by
  let R := fun y => direction (-q y)
  let Y := fun y => R y * W y
  let D := fun y => R y * (deriv W y - (((deriv q y : ℝ) : ℂ)*Complex.I)*W y)
  have dy (y : ℝ) : HasDerivAt Y (D y) y := by
    have dr := ((dq y).hasDerivAt.neg.ofReal_comp.mul_const Complex.I).cexp
    apply (dr.mul (dw y).hasDerivAt).congr_deriv
    dsimp only [D,R,direction,Pi.neg_apply]
    push_cast
    ring
  have unit (y : ℝ) : ‖R y‖ = 1 := dir_unit _
  have rotate (y : ℝ) : ‖W y - direction (q y)‖ = ‖Y y - 1‖ := by
    have inv : R y * direction (q y) = 1 := by
      unfold R direction
      rw [←Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,Complex.exp_zero]
    rw [←one_mul ‖W y - direction (q y)‖,←unit y,←norm_mul,mul_sub,inv]
  have bound (y : ℝ) (hy : y ∈ Icc 0 period) : ‖D y‖ ≤ e₁ := by
    unfold D
    rw [norm_mul, unit, one_mul]
    exact err y hy
  have mv := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (dy y).hasDerivWithinAt) bound (left_mem_Icc.mpr period_pos.le) hx
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at mv
  rw [rotate] at start ⊢
  have tri := dist_triangle (Y x) (Y 0) 1
  simp only [dist_eq_norm] at tri
  linarith only [tri,mv,start,mul_le_mul_of_nonneg_right hx.2 ((norm_nonneg _).trans (err x hx))]

/-- Adding π reverses the unit direction. The approximate primitive
therefore enters the terminal comparison with a plus sign. -/
theorem factor_slope {q f A : ℝ → ℝ} {W : ℝ → ℂ}
    (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ 1/10^7)
    (err : ∀ x ∈ Icc 0 period, ‖deriv W x - (((deriv q x : ℝ) : ℂ)*Complex.I)*W x‖ ≤ 1/10^7)
    (phase : ∀ x ∈ Icc 0 period, |f x - (q x + Real.pi)| ≤ 1/10^7)
    (trace : ∀ x ∈ Icc 0 period, |deriv A x - (W x).im| ≤ 1/10^7)
    (x : ℝ) (hx : x ∈ Icc 0 period) : |deriv A x + (direction (f x)).im| ≤ 1/10^6 := by
  have w := (Complex.abs_im_le_norm _).trans (factor_transport dq dw start err x hx)
  have u := (Complex.abs_im_le_norm _).trans ((dir_lip _ _).trans (phase x hx))
  have turn : direction (q x + Real.pi) = -direction (q x) := by
    simp [direction, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  rw [turn,Complex.sub_im,Complex.neg_im] at u
  rw [Complex.sub_im,period] at w
  obtain ⟨l₁,r₁⟩ := abs_le.mp (trace x hx)
  obtain ⟨l₂,r₂⟩ := abs_le.mp w
  obtain ⟨l₃,r₃⟩ := abs_le.mp u
  exact abs_le.mpr ⟨by linarith only [l₁,l₂,l₃,Real.pi_lt_d4],
    by linarith only [r₁,r₂,r₃,Real.pi_lt_d4]⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_transport
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_slope

