import Migration.MaterialInteriorOrbit
import Migration.ProjectedClosedRegular

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle
open Flow GeometricRate PhysicalModes MaterialOrbit.Forward
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

/-- Physical-to-Fourier realization for the closure-projected curve.
Regularity and closure establish the branch of the corrected angle
without any supplied numerical bound on the discarded mean. -/
theorem orbit_of_projected_velocity (conn:OrdConnected J) {a b:ℝ} (ha:a∈J) (hb:b∈J)
    (ab:a<b) (flow:∀t∈Ioo a b,∀x,D.frameNormal t x= -force (D.position t) x)
    {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (per:Function.Periodic φ D.period) {ρ:ℝ} (pos:0<ρ) (g:ℂ)
    (vel:∀x,deriv (D.position a) x=(ρ:ℂ)*(direction (φ x)-g)) :
    ‖g‖<1 ∧ Nonempty (Realization D a b ((corrected g) ∘ φ)) := by
  have hd (x:ℝ) : HasDerivAt (D.position a) (ρ • (direction (φ x)-g)) x := by
    rw [Complex.real_smul,←vel]
    exact ((D.position_slice_smooth ha).differentiable (by simp) x).hasDerivAt
  have small:=norm_lt_one_of_closed D.period_pos pos (D.periodic a ha) (D.immersion a ha)
    (fun x=>unit_direction (φ x)) hd
  exact ⟨small,of_initial_angle D conn ha hb ab flow ((differentiable_corrected small).comp diff)
    (tangent_corrected pos small vel) (fun x=>congrArg (corrected g) (per x))⟩

/-- Exactly closed primitive of the prescribed tangent, centered by an arbitrary
translation. The signed scale implements the half-turn used by the example. -/
def reflectedPrimitive (φ:ℝ→ℝ) (g center:ℂ) (x:ℝ) : ℂ :=
  center-(8:ℂ)*((∫s in 0..x,direction (φ s))-(x:ℂ)*g)

theorem reflected_deriv {φ:ℝ→ℝ} (diff:Differentiable ℝ φ) (g center:ℂ) (x:ℝ) :
    HasDerivAt (reflectedPrimitive φ g center)
      ((8:ℂ)*(direction (φ x+Real.pi)-(-g))) x := by
  have ct:Continuous (fun s=>direction (φ s)) := by
    unfold direction
    have cφ:=diff.continuous
    fun_prop
  have dp:=intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 x)
    ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
  have dx:=((hasDerivAt_id x).ofReal_comp.mul_const g)
  apply (((dp.sub dx).const_mul (8:ℂ)).const_sub center).congr_deriv
  have turn : direction (φ x+Real.pi)= -direction (φ x) := by
    simp [direction,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  rw [turn]
  simp
  ring

/-- An actual flow whose initial position is the reflected and translated
primitive used in the example enters the Fourier equation with its exact
corrected phase after the arclength change. -/
theorem of_reflected_primitive (conn:OrdConnected J) {a b:ℝ} (ha:a∈J) (hb:b∈J)
    (ab:a<b) (flow:∀t∈Ioo a b,∀x,D.frameNormal t x= -force (D.position t) x)
    {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (per:Function.Periodic φ D.period) (g center:ℂ)
    (start:D.position a=reflectedPrimitive φ g center) :
    ‖g‖<1 ∧ Nonempty (Realization D a b (fun x=>corrected (-g) (φ x+Real.pi))) := by
  have result:=orbit_of_projected_velocity D conn ha hb ab flow (diff.add_const Real.pi)
    (per.add (fun _=>rfl : Function.Periodic (fun _ : ℝ=>Real.pi) D.period))
    (ρ:=8) (by norm_num) (-g) (fun x=>by rw [start];exact (reflected_deriv diff g center x).deriv)
  simpa only [Function.comp_def,norm_neg] using result

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.of_reflected_primitive
