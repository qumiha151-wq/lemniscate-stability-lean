import Migration.MaterialClosedTimeOrbit
import Migration.ProjectedOrbit

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow GeometricRate
variable {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b)

/-- Closure and regularity of the initial immersion select the corrected
angle. The given motion only satisfies the PDE in the open physical slab. -/
theorem of_projected_velocity (flow:D.Elastic) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (per:Function.Periodic φ D.period) {ρ:ℝ} (pos:0<ρ) (g:ℂ)
    (vel:∀x,deriv (D.position a) x=(ρ:ℂ)*(direction (φ x)-g)) :
    ‖g‖<1 ∧ Nonempty (Realization D ab (ProjectedAngle.corrected g ∘ φ)) := by
  have ha:a∈Icc a b:=⟨le_rfl,ab.le⟩
  have hd (x:ℝ) : HasDerivAt (D.position a) (ρ • (direction (φ x)-g)) x := by
    rw [Complex.real_smul,←vel]
    exact ((joint_smooth_space_slice D.smooth ha).differentiable (by simp) x).hasDerivAt
  have small:=ProjectedAngle.norm_lt_one_of_closed D.period_pos pos (D.periodic a ha) (D.immersion a ha)
    (fun x=>ProjectedAngle.unit_direction (φ x)) hd
  exact ⟨small,of_initial_angle D ab flow ((ProjectedAngle.differentiable_corrected small).comp diff)
    (ProjectedAngle.tangent_corrected pos small vel) (fun x=>congrArg (ProjectedAngle.corrected g) (per x))⟩

theorem of_reflected_primitive (flow:D.Elastic) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (per:Function.Periodic φ D.period) (g center:ℂ)
    (start:D.position a=ProjectedAngle.reflectedPrimitive φ g center) :
    ‖g‖<1 ∧ Nonempty (Realization D ab (fun x=>ProjectedAngle.corrected (-g) (φ x+Real.pi))) := by
  have result:=of_projected_velocity D ab flow (diff.add_const Real.pi)
    (per.add (fun _=>rfl : Function.Periodic (fun _:ℝ=>Real.pi) D.period)) (ρ:=8) (by norm_num) (-g)
    (fun x=>by rw [start];exact (ProjectedAngle.reflected_deriv diff g center x).deriv)
  simpa only [Function.comp_def,norm_neg] using result

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.of_projected_velocity
#print axioms MigrationGeometry.RestartDuhamel.OneSided.of_reflected_primitive
