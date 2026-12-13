import Migration.VariationUniform

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow GeometricRate RestartTube
variable {H r : ℝ} {θ : ℝ → ℝ → ℝ}

theorem native_tangent (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) (t x : ℝ) :
    tangent (nativeX b r θ t) x = direction (θ t x) := by
  have nz : (radiusFromPhase r θ t:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (metric_positive hr θ t).ne'
  rw [tangent, arcDerivative, uniform_native p hr, (p.nativeX_space b r t x).deriv,
    density, Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel_left₀ nz _

theorem native_frame (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) (t x : ℝ) :
    normal (nativeX b r θ t) x = Complex.I * direction (θ t x) := by
  rw [normal, native_tangent p hr]

/-- This identity uses only spatial derivatives of a slice, so it also
holds at time zero and for the extended phase history. -/
theorem native_force (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) (t x : ℝ) :
    force (nativeX b r θ t) x = -normalRate (θ t) x / (radiusFromPhase r θ t)^3 := by
  have sm : ContDiff ℝ 4 (θ t) := (p.smooth t).of_le (by decide)
  have jet (k : ℕ) (hk : k < 4) (y : ℝ) :
      HasDerivAt (iteratedDeriv k (θ t)) (iteratedDeriv (k+1) (θ t) y) y := by
    rw [iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv k (by exact_mod_cast hk) y).hasDerivAt
  have hp := metric_positive hr θ t
  have frame : AngularSlice (nativeX b r θ t) (fun y => direction (θ t y))
      (iteratedDeriv 1 (θ t)) (iteratedDeriv 2 (θ t)) (radiusFromPhase r θ t) := by
    refine ⟨hp, fun y => (p.nativeX_space b r t y).deriv,
      fun y => ProjectedAngle.unit_direction _, fun y => direction_rate ?_, jet 1 (by decide)⟩
    simpa only [iteratedDeriv_zero] using jet 0 (by decide) y
  have grad := funext (fun y => (frame.components y).2)
  rw [force, curvatureSecond, arcDerivative, uniform_native p hr, (frame.components x).1, grad,
    ((jet 2 (by decide) x).div_const ((radiusFromPhase r θ t)^2)).deriv,
    normalRate, smul_eq_mul]
  field_simp [hp.ne']

theorem native_normal_cont (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) :
    Continuous (fun z : ℝ × ℝ => normal (nativeX b r θ z.1) z.2) := by
  simp only [native_frame p hr, direction]
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.cont).mul continuous_const))

theorem native_force_cont (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) :
    Continuous (fun z : ℝ × ℝ => force (nativeX b r θ z.1) z.2) := by
  simp only [native_force p hr, normalRate, neg_neg]
  exact ((p.joint 3).add (((p.joint 1).pow 3).div_const 2)).div
    (((p.r_cont r).comp continuous_fst).pow 3)
    (fun z => pow_ne_zero _ (metric_positive hr θ z.1).ne')

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.native_frame
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.native_force
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.native_normal_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.native_force_cont

