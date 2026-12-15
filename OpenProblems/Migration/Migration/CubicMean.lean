import Migration.CubicDefect

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open LocalRate

variable {S : ℝ} {f : ℝ → ℝ → ℝ} {F : Series}

/-- Every point of the original interval is allowed, even if
nonconstancy there is not yet known. -/
theorem unprojected_error (hS : 0 < S) (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (pf : ∀ t, Function.Periodic (f t) period) (endpt : ‖centreDir f S‖ < 1)
    (hf : ∀ s x, f s x = realVal F (1-2*s/S) x + Real.pi)
    {A : ℝ} (pos : 0 < A) (deg : ∀ z ∈ loadS S F, z.1 ≤ 80) (h : moment (loadS S F) ≤ A^2)
    (s : ℝ) (hs : s ∈ Icc 0 S) :
    DifferentiableAt ℝ (centreDir f) s ∧ S*‖(logRate (f s):ℂ)*centreDir f s +
      deriv (centreDir f) s‖ ≤ 195*A := by
  obtain ⟨p,e⟩ := shifted_piece sf pf endpt
  have a := (mul_le_mul_of_nonneg_left (p.closure_bound (s-S)) hS.le).trans
    (defect_at_shift hS sf hf e pos deg h s hs)
  have ce : centreDir p.f = fun y => centreDir f (y+S) := by
    funext x
    simp only [centreDir,e]
  have di := (projected_primitive (ρ:=fun _ => 1) (b:=fun _ => 0) sf contDiff_const
    contDiff_const pf).1.differentiable (by simp)
  have d := (di ((s-S)+S)).hasDerivAt.scomp (s-S) ((hasDerivAt_id' (s-S)).add_const S)
  simp only [Function.comp_def,one_smul,sub_add_cancel] at d
  rw [closureRate,ce,d.deriv,e,sub_add_cancel] at a
  exact ⟨di s,by simpa only [sub_add_cancel] using a⟩

theorem trial_speed {u : Cubic} {x : ℝ} (hS : 0 < S) :
    HasDerivAt (fun v => u.eval (1-v/S)) (-u.slope (1-x/S)/S) x := by
  apply ((u.eval_deriv _).comp x (((hasDerivAt_id' x).div_const S).const_sub 1)).congr_deriv
  field_simp

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.unprojected_error
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.trial_speed
