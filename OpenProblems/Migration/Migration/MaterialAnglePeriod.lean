import Migration.MaterialAngleLift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow GeometricRate
variable {J : Set ℝ} (D : SmoothPeriodicImmersion J)

theorem rate_periodic {t : ℝ} (ht : t∈J) :
    Function.Periodic (D.velocityGradientNormal t) D.period := by
  have p:=arcDerivative_periodic (D.position_slice_smooth ht) (D.periodic t ht)
    ((D.velocity_slice_smooth ht).differentiable (by simp)) (D.velocity_periodic ht)
  intro x
  simp only [SmoothPeriodicImmersion.velocityGradientNormal,p x,
    normal_periodic (D.position_slice_smooth ht) (D.periodic t ht) x]

/-- The jump in angle after one parameter period is conserved along the
actual material motion. The curve is allowed any winding number. -/
theorem angle_jump (conn : OrdConnected J) {a t : ℝ} (ha : a∈J) (ht : t∈J) (q x : ℝ) :
    angle D a q t (x+D.period)-angle D a q t x =
      ∫s in 0..D.period,density D a s := by
  let jump := fun r=>angle D a q r (x+D.period)-angle D a q r x
  have d (r : ℝ) (hr : r∈J) : HasDerivAt jump 0 r := by
    have dr:=(angle_time D conn ha hr q (x+D.period)).sub (angle_time D conn ha hr q x)
    change HasDerivAt jump (D.velocityGradientNormal r (x+D.period)-D.velocityGradientNormal r x) r at dr
    rwa [rate_periodic D hr x,sub_self] at dr
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=t)
    (fun r hr=>d r (conn.uIcc_subset ha ht hr)) (intervalIntegrable_const (c:=(0:ℝ)))
  have same : jump t=jump a := sub_eq_zero.mp (by simpa using e.symm)
  have p : Function.Periodic (density D a) D.period :=
    (speed_periodic (D.position_slice_smooth ha) (D.periodic a ha)).mul
      (curvature_periodic (D.position_slice_smooth ha) (D.immersion a ha) (D.periodic a ha))
  have c := (joint_smooth_space_slice (density_smooth D) ha).continuous
  have add : (∫s in 0..x,density D a s)+(∫s in x..x+D.period,density D a s)=
      ∫s in 0..x+D.period,density D a s := intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x)
    (c.intervalIntegrable x (x+D.period))
  have equ : (∫s in x..x+D.period,density D a s)=∫s in 0..D.period,density D a s := by
    simpa only [zero_add] using p.intervalIntegral_add_eq x 0
  change jump t=_
  rw [same]
  dsimp only [jump,angle]
  linarith only [add,equ]

theorem angle_periodic (conn : OrdConnected J) {a t : ℝ} (ha : a∈J) (ht : t∈J) (q : ℝ)
    (zero : (∫s in 0..D.period,density D a s)=0) :
    Function.Periodic (angle D a q t) D.period := by
  intro x
  exact sub_eq_zero.mp ((angle_jump D conn ha ht q x).trans zero)

/-- The principal argument is used at a single anchor, so no branch choice
along the moving curve is required. -/
theorem exists_periodic_lift (conn : OrdConnected J) {a : ℝ} (ha : a∈J)
    (zero : (∫s in 0..D.period,density D a s)=0) :
    ∃θ:ℝ→ℝ→ℝ,ContDiffOn ℝ ∞ (Function.uncurry θ) (J ×ˢ (univ:Set ℝ)) ∧
      (∀t∈J,Function.Periodic (θ t) D.period) ∧
      ∀t∈J,∀s,tangent (D.position t) s=direction (θ t s) := by
  let T:=tangent (D.position a) 0
  have n : ‖T‖=1 := tangent_unit (D.immersion a ha) 0
  have anchor : T=direction (Complex.arg T) := by
    simpa only [n,Complex.ofReal_one,one_mul,direction] using (Complex.norm_mul_exp_arg_mul_I T).symm
  exact ⟨angle D a (Complex.arg T),angle_smooth D conn ha _,fun _ ht=>angle_periodic D conn ha ht _ zero,
    fun _ ht=>angle_lifts D conn ha anchor ht⟩

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.exists_periodic_lift
