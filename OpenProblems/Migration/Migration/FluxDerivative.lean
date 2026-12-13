import Migration.ScalarFinal

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow GeometricRate
set_option backward.isDefEq.respectTransparency false

/-- Differentiate the centered angular primitive first in time, then in space.
The second term accounts for the time derivative of the mean direction. -/
theorem time_space (p : AngularPiece) (s x : ℝ) :
    HasDerivAt (fun t => deriv (fun u => centeredPrimitive (p.f u) t) s)
      (((deriv (fun u => p.f u x) s : ℝ) : ℂ)*Complex.I*direction (p.f s x) -
        deriv (centreDir p.f) s) x := by
  obtain ⟨V, dx, ds⟩ := common_mixed_velocity
    (f := fun u => centeredPrimitive (p.f u)) isOpen_univ isOpen_univ
    (centeredPrimitive_smooth p.sf).contDiffOn (mem_univ s) (mem_univ x)
  have slope : (fun u => deriv (centeredPrimitive (p.f u)) x) =
      fun u => direction (p.f u x) - centreDir p.f u := by
    funext u
    have cf : Continuous (p.f u) :=
      p.sf.continuous.comp (continuous_const.prodMk continuous_id)
    rw [(centeredPrimitive_deriv cf x).deriv]
    simp only [meanX, centreDir, div_eq_inv_mul]
  rw [slope] at ds
  have sf : ContDiff ℝ ∞ (fun u => p.f u x) :=
    p.sf.comp (contDiff_id.prodMk contDiff_const)
  have sc := (projected_primitive (ρ := fun _ => 1) (b := fun _ => 0)
    p.sf contDiff_const contDiff_const p.pf).1
  exact dx.congr_deriv (ds.unique ((direction_rate
    (sf.differentiable (by simp) s).hasDerivAt).sub
      (sc.differentiable (by simp) s).hasDerivAt))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.time_space
