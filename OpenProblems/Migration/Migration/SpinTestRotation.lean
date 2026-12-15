import Migration.ArcPathFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The infinitesimal generator of the phase is skew-adjoint. Its
integrating factor is an isometry, independently of angular speed. -/
theorem unit_interval (q : ℝ → ℝ) (dθ : Differentiable ℝ q) (P:ℝ→ℂ) (dp:Differentiable ℝ P) {e d:ℝ}
    (start:‖P 0-direction (q 0)‖≤e)
    (res:∀x∈Icc 0 1,
      ‖deriv P x-Complex.I*((deriv q x:ℝ):ℂ)*P x‖≤d)
    {x:ℝ} (hx:x∈Icc 0 1) : ‖P x-direction (q x)‖≤e+d*x := by
  let F:=fun y=>direction (-q y)
  let A:=fun y=>F y*P y
  have unit (y:ℝ):‖F y‖=1:=ProjectedAngle.unit_direction _
  have inv (y:ℝ):F y*direction (q y)=1:=by
    dsimp only [F,direction]
    rw [←Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,Complex.exp_zero]
  have norm_eq (y:ℝ):‖P y-direction (q y)‖=‖A y-1‖:=by
    calc ‖P y-direction (q y)‖=‖F y*(P y-direction (q y))‖:=by rw [norm_mul,unit,one_mul]
         _=_:=by rw [mul_sub,inv]
  let v:=fun y=>F y*(deriv P y-Complex.I*((deriv q y:ℝ):ℂ)*P y)
  have derivA (y:ℝ):HasDerivAt A (v y) y:=by
    have df:=(((dθ y).hasDerivAt.neg.ofReal_comp.mul_const Complex.I).cexp)
    apply (df.mul (dp y).hasDerivAt).congr_deriv
    dsimp only [F,v,direction,Pi.neg_apply]
    push_cast
    ring
  have b:= (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _=>(derivA y).hasDerivWithinAt) (C:=d) (fun y hy=>by
      dsimp only [v]; rw [norm_mul,unit,one_mul]; exact res y hy)
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hx
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at b
  rw [norm_eq] at start ⊢
  have tr:=dist_triangle (A x) (A 0) 1
  simp only [dist_eq_norm] at tr
  linarith only [tr,b,start]

def combine (u v : ℝ → ℝ) (s : ℝ) : ℂ := (u s:ℂ)+(v s:ℂ)*Complex.I

theorem derivative {u v : ℝ → ℝ} (a : Differentiable ℝ u) (b : Differentiable ℝ v)
    (s : ℝ) : HasDerivAt (combine u v) (combine (deriv u) (deriv v) s) s :=
  (a s).hasDerivAt.ofReal_comp.add ((b s).hasDerivAt.ofReal_comp.mul_const Complex.I)

theorem norm_pair (x y : ℝ) : ‖(x:ℂ)+(y:ℂ)*Complex.I‖ ≤ |x|+|y| := by
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Complex.norm_I,mul_one]

theorem residual (q u v : ℝ → ℝ) (a : Differentiable ℝ u) (b : Differentiable ℝ v)
    (s : ℝ) :
    ‖deriv (combine u v) s-Complex.I*((deriv q s:ℝ):ℂ)*combine u v s‖ ≤
      |deriv u s+deriv q s*v s|+|deriv v s-deriv q s*u s| := by
  rw [(derivative a b s).deriv]
  apply le_trans _ (norm_pair _ _)
  refine le_of_eq (congrArg norm ?_)
  unfold combine
  push_cast
  linear_combination -((deriv q s : ℝ):ℂ)*(v s:ℂ)*Complex.I_sq

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.unit_interval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.derivative
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.residual
