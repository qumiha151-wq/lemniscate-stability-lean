import Migration.MaterialInitialAngle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle
open Flow GeometricRate

theorem unit_direction (p : ℝ) : ‖direction p‖=1 := by
  simp [direction,Complex.norm_exp,Complex.mul_re]

private theorem direction_add (p q : ℝ) : direction (p+q)=direction p*direction q := by
  simp only [direction,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- The factor left after removing the proposed direction from the projected tangent. -/
def residual (g : ℂ) (p : ℝ) := 1-g*direction (-p)

theorem residual_pos {g : ℂ} (small : ‖g‖<1) (p : ℝ) : 0<(residual g p).re := by
  have e:=(g*direction (-p)).re_le_norm
  rw [norm_mul,unit_direction,mul_one] at e
  simp only [residual,Complex.sub_re,Complex.one_re]
  linarith

/-- Continuous real phase of the projected tangent; its correction always lies
in the right-half-plane branch of the argument. -/
def corrected (g : ℂ) (p : ℝ) : ℝ := p+(residual g p).arg

theorem differentiable_corrected {g : ℂ} (small : ‖g‖<1) : Differentiable ℝ (corrected g) := by
  intro p
  have d : DifferentiableAt ℝ (residual g) p := by
    unfold residual direction
    fun_prop
  have logd:=d.hasDerivAt.clog_real (Or.inl (residual_pos small p))
  have imd:=Complex.imCLM.differentiableAt.comp p logd.differentiableAt
  change DifferentiableAt ℝ (fun q=>(Complex.log (residual g q)).im) p at imd
  change DifferentiableAt ℝ (fun q=>q+(residual g q).arg) p
  apply differentiableAt_id.add
  simpa only [Complex.log_im] using imd

private theorem rotate_residual (p : ℝ) (g : ℂ) :
    direction p*residual g p=direction p-g := by
  have inv:direction p*direction (-p)=1:=by rw [←direction_add];simp [direction]
  unfold residual
  calc
    _=direction p-g*(direction p*direction (-p)) := by ring
    _=_ := by rw [inv,mul_one]

theorem normalized_direction (g : ℂ) (p : ℝ) :
    (‖direction p-g‖:ℂ)*direction (corrected g p)=direction p-g := by
  have n : ‖direction p-g‖=‖residual g p‖ := by
    rw [←rotate_residual,norm_mul,unit_direction,one_mul]
  rw [n,corrected,direction_add,mul_left_comm]
  exact (congrArg (direction p*·) (Complex.norm_mul_exp_arg_mul_I (residual g p))).trans
    (rotate_residual p g)

private theorem cancel_scale {r n v d : ℂ} (hr:r≠0) (hn:n≠0) (eq:n*d=v) :
    (r*n)⁻¹*(r*v)=d := by
  rw [←eq,←mul_assoc r n d,inv_mul_cancel_left₀ (mul_ne_zero hr hn)]

/-- Unit tangent of the actual closed primitive, for any positive scale.
Subtracting a mean changes the initial angle by the residual argument. -/
theorem tangent_corrected {γ : ℝ→ℂ} {φ : ℝ→ℝ} {ρ : ℝ} {g : ℂ}
    (positive : 0<ρ) (small : ‖g‖<1)
    (vel : ∀x,deriv γ x=(ρ:ℂ)*(direction (φ x)-g)) (x : ℝ) :
    tangent γ x=direction (corrected g (φ x)) := by
  have nz : direction (φ x)-g≠0 := by
    intro e
    have normeq:=congrArg norm (sub_eq_zero.mp e)
    rw [unit_direction] at normeq
    linarith
  have speed_eq : speed γ x=ρ*‖direction (φ x)-g‖ := by
    rw [speed,vel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
  have hn : (‖direction (φ x)-g‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have hr : (ρ:ℂ)≠0 := by exact_mod_cast positive.ne'
  rw [tangent,arcDerivative,vel,speed_eq,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
  exact cancel_scale hr hn (normalized_direction g (φ x))

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.differentiable_corrected
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.tangent_corrected
