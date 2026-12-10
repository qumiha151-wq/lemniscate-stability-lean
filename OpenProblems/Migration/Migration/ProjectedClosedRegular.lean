import Migration.ProjectedInitialAngle
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle
open Flow GeometricRate

/-- A regular closed primitive of a field of unit vectors minus a constant
forces that constant into the open unit disk. At an extremum of the
projection onto the constant, the derivative is perpendicular to it. -/
theorem norm_lt_one_of_closed {γ T : ℝ→ℂ} {P ρ : ℝ} {g : ℂ}
    (period_pos : 0<P) (scale : 0<ρ) (periodic : Function.Periodic γ P)
    (regular : ∀x,deriv γ x≠0) (unit : ∀x,‖T x‖=1)
    (vel : ∀x,HasDerivAt γ (ρ • (T x-g)) x) : ‖g‖<1 := by
  let f:=fun x=>inner ℝ (γ x) g
  have df (x:ℝ) : HasDerivAt f (ρ*inner ℝ (T x-g) g) x := by
    simpa only [f,inner_zero_right,zero_add,real_inner_smul_left] using
      (vel x).inner ℝ (hasDerivAt_const x g)
  have eq : f 0=f P := by
    have e:γ P=γ 0:=by simpa using periodic 0
    simp only [f,e]
  obtain ⟨x,_,z⟩:=exists_hasDerivAt_eq_zero period_pos
    (f:=f) (fun y _=>(df y).continuousAt.continuousWithinAt) eq (fun y _=>df y)
  have ortho:= (mul_eq_zero.mp z).resolve_left scale.ne'
  have nz : T x-g≠0 := by
    intro eqv
    apply regular x
    rw [(vel x).deriv,eqv,smul_zero]
  have e:=norm_add_sq_real (T x-g) g
  rw [sub_add_cancel,unit,ortho] at e
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr nz),norm_nonneg g]

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.norm_lt_one_of_closed
