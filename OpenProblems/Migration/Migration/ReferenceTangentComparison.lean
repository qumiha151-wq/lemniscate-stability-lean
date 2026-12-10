import Migration.ReferenceGeometry

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open GeometricRate PhysicalModes ProjectedAngle

/-- Testing a finite tangent against the scalar phase ODE costs only
    the integral of the defect because the integrating factor is unitary. -/
theorem tangent_comparison (P:ℝ→ℂ) (dp:Differentiable ℝ P) {e d:ℝ}
    (start:‖P 0-field 0‖≤e)
    (res:∀x∈Icc 0 PhysicalModes.period,
      ‖deriv P x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*P x‖≤d)
    {x:ℝ} (hx:x∈Icc 0 PhysicalModes.period) : ‖P x-field x‖≤e+d*x := by
  let F:=fun y=>direction (-initialAngle y)
  let A:=fun y=>F y*P y
  have unit (y:ℝ):‖F y‖=1:=unit_direction _
  have inv (y:ℝ):F y*field y=1:=by
    dsimp only [F,field,direction]
    rw [←Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,Complex.exp_zero]
  have norm_eq (y:ℝ):‖P y-field y‖=‖A y-1‖:=by
    calc ‖P y-field y‖=‖F y*(P y-field y)‖:=by rw [norm_mul,unit,one_mul]
         _=_:=by rw [mul_sub,inv]
  let v:=fun y=>F y*(deriv P y-Complex.I*((deriv initialAngle y:ℝ):ℂ)*P y)
  have derivA (y:ℝ):HasDerivAt A (v y) y:=by
    have dθ:Differentiable ℝ initialAngle:=(raw_smooth referenceModes).differentiable (by simp)
    have df:=(((dθ y).hasDerivAt.neg.ofReal_comp.mul_const Complex.I).cexp)
    apply (df.mul (dp y).hasDerivAt).congr_deriv
    dsimp only [F,v,direction,Pi.neg_apply]
    push_cast
    ring
  have b:= (convex_Icc (0:ℝ) PhysicalModes.period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _=>(derivA y).hasDerivWithinAt) (C:=d) (fun y hy=>by
      dsimp only [v]; rw [norm_mul,unit,one_mul]; exact res y hy)
    (show (0:ℝ)∈Icc 0 PhysicalModes.period from ⟨le_rfl,PhysicalModes.period_pos.le⟩) hx
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at b
  rw [norm_eq] at start ⊢
  have tr:=dist_triangle (A x) (A 0) 1
  simp only [dist_eq_norm] at tr
  linarith only [tr,b,start]

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.tangent_comparison
