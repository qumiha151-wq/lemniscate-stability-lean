import Migration.ClosedProjectionForce
import Migration.ProjectionCoefficientGeometry

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.Flow
open ClosureProjection

/-- Pointwise discrepancy of the projected angular reference's velocity and the
actual nonlinear elastic normal force, before adding the primitive of the angular
residual. The curvature, elastic force and normal all come from the same curve. -/
theorem closed_reference_force_defect {γ T : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (g : ℂ) (small : ‖g‖≤1/100) (v w j : ℝ → ℝ)
    (vel : ∀ x,deriv γ x=(ρ:ℂ)*(T x-g)) (unit : ∀x,‖T x‖=1)
    (turn : ∀x, HasDerivAt T ((v x:ℂ)*Complex.I*T x) x)
    (dv : ∀x, HasDerivAt v (w x) x) (dw : ∀x, HasDerivAt w (j x) x)
    (x U : ℝ) :
    |ρ^3*force γ x - (j x+(v x)^3/2)*inner ℝ (Complex.I*T x) (normal γ x)
      + U*inner ℝ (T x) (normal γ x)|
      ≤ ‖g‖*(7*|j x|+16*|v x*w x|+12*|v x|^3+(102/100)*|U|) := by
  have reg (y : ℝ) : T y-g ≠ 0 := by
    intro h
    have n := unit y
    rw [sub_eq_zero.mp h] at n
    linarith
  have sp (y : ℝ) : speed γ y=ρ*‖T y-g‖ := by
    rw [speed,vel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have met (y : ℝ) : (speed γ y)⁻¹=e g (T y)/ρ := by rw [sp]; simp [e,div_eq_mul_inv]
  have normSq (y : ℝ) : (T y).re^2+(T y).im^2=1 := by
    have h := Complex.normSq_eq_norm_sq (T y)
    rw [unit y,one_pow,Complex.normSq_apply] at h
    linarith only [h]
  have shape (y : ℝ) : curvature γ y=v y*c g (T y)/ρ := by
    rw [projected_curvature hp g v vel turn reg normSq y]
    unfold c R e
    ring_nf
  have jets (y : ℝ) := spatial_jets T g y (v y) unit (turn y) (reg y)
  have form := projected_force_from_metric hp v w j
    (fun y=>e g (T y)) (fun y=>eθ g (T y)) (fun y=>c g (T y)) (fun y=>cθ g (T y))
    (fun y=>cθθ g (T y)) met shape dv dw (fun y=>(jets y).1) (fun y=>(jets y).2.1)
    (fun y=>(jets y).2.2) x
  have frame : normal γ x=(e g (T x):ℂ)*(Complex.I*(T x-g)) := by
    rw [normal,tangent,arcDerivative,vel,met,Complex.real_smul,Complex.ofReal_div]
    have nz : (ρ:ℂ)≠0 := by exact_mod_cast hp.ne'
    field_simp [nz]
  obtain ⟨tpart,npart⟩ := projected_components g (T x) (unit x)
  obtain ⟨J,A,B,D⟩ := coefficient_bounds g (T x) (unit x) small
  have estimate := projected_normal_error J A B D (v x) (w x) (j x) U
  rw [frame,tpart,npart,form]
  convert estimate using 1
  congr 1
  ring

end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.closed_reference_force_defect
