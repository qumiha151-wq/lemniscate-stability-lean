import Migration.DirectFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Testing a finite tangent against the scalar phase ODE costs only
    the integral of the defect because the integrating factor is unitary. -/
theorem comparison (q : ℝ → ℝ) (dθ : Differentiable ℝ q) (P:ℝ→ℂ) (dp:Differentiable ℝ P) {e d:ℝ}
    (start:‖P 0-direction (q 0)‖≤e)
    (res:∀x∈Icc 0 PhysicalModes.period,
      ‖deriv P x-Complex.I*((deriv q x:ℝ):ℂ)*P x‖≤d)
    {x:ℝ} (hx:x∈Icc 0 PhysicalModes.period) : ‖P x-direction (q x)‖≤e+d*x := by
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
  have b:= (convex_Icc (0:ℝ) PhysicalModes.period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _=>(derivA y).hasDerivWithinAt) (C:=d) (fun y hy=>by
      dsimp only [v]; rw [norm_mul,unit,one_mul]; exact res y hy)
    (show (0:ℝ)∈Icc 0 PhysicalModes.period from ⟨le_rfl,PhysicalModes.period_pos.le⟩) hx
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at b
  rw [norm_eq] at start ⊢
  have tr:=dist_triangle (A x) (A 0) 1
  simp only [dist_eq_norm] at tr
  linarith only [tr,b,start]


def perturb (q : ℝ → ℝ) (a x : ℝ) := q x - a*Real.sin x

def seedDir (q : ℝ → ℝ) (a x : ℝ) := direction (perturb q a x)

def shift (P : ℝ → ℂ) (x : ℝ) := (-Complex.I)*(Real.sin x:ℂ)*P x

/-- Only a single trigonometric polynomial is needed for a full interval
of choices for the coefficient of the fundamental frequency. -/
structure Fits (q : ℝ → ℝ) (P : ℝ → ℂ) : Prop where
  diff : Differentiable ℝ q
  smooth : Differentiable ℝ P
  start : ‖P 0-direction (q 0)‖ ≤ 1/10^9
  ode : ∀ x ∈ Icc 0 period, ‖deriv P x-Complex.I*((deriv q x:ℝ):ℂ)*P x‖ ≤ 1/10^8

theorem Fits.close {q : ℝ → ℝ} {P : ℝ → ℂ} (h : Fits q P)
    {x : ℝ} (hx : x ∈ Icc 0 period) : ‖direction (q x)-P x‖ ≤ 1/10^7 := by
  rw [norm_sub_rev]
  have b := comparison _ h.diff _ h.smooth h.start h.ode hx
  have e : period < 7 := by unfold period;linarith only [Real.pi_lt_d4]
  linarith only [hx.2,e,b]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.comparison
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.close
