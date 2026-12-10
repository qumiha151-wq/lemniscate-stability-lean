import Migration.ProjectedOrbit
import Migration.ConcreteAngleTable
import Migration.ClosureMean

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes GeometricRate ProjectedAngle MaterialOrbit.Forward

def initialAngle := raw referenceModes
def field (x:ℝ) := direction (initialAngle x)
def average (f:ℝ→ℂ) : ℂ := PhysicalModes.period⁻¹ • (∫x in 0..PhysicalModes.period,f x)
def discarded := average field
def primitive (x:ℝ) : ℂ := (∫s in 0..x,field s)-(x:ℂ)*discarded
def center : ℂ := Complex.I*(9/40)+(8:ℂ)*average primitive
def curve := reflectedPrimitive initialAngle discarded center

private theorem diff : Differentiable ℝ initialAngle := (raw_smooth referenceModes).differentiable (by simp)
private theorem cont : Continuous field := by
  have h:=diff.continuous
  unfold field direction
  fun_prop

/-- Strict regularity of the concrete closed reference is independent of
the numerical size estimate for its discarded mean. -/
theorem discarded_lt_one : ‖discarded‖<1 := by
  have d:=((diff 0).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp
  apply norm_mean_lt_one period_pos cont (fun x=>unit_direction (initialAngle x)) d
  simp only [ne_eq,mul_eq_zero,not_or]
  have nd : ((deriv initialAngle 0:ℝ):ℂ)≠0:=by exact_mod_cast raw_deriv_ne_zero referenceModes
  simp [Complex.exp_ne_zero,Complex.I_ne_zero,nd]

theorem regular (x:ℝ) : deriv curve x≠0 := by
  rw [show deriv curve x=_ from (reflected_deriv diff discarded center x).deriv]
  apply mul_ne_zero (by norm_num)
  intro e
  have n:=congrArg norm (sub_eq_zero.mp e)
  rw [norm_neg,unit_direction] at n
  linarith only [discarded_lt_one,n]

theorem periodic : Function.Periodic curve PhysicalModes.period := by
  have p:Function.Periodic field PhysicalModes.period:=fun x=>congrArg direction (raw_periodic referenceModes x)
  have total:(∫s in (0:ℝ)..PhysicalModes.period,field s)=(PhysicalModes.period:ℂ)*discarded := by
    change _=(PhysicalModes.period:ℂ)*(PhysicalModes.period⁻¹ • (∫s in (0:ℝ)..PhysicalModes.period,field s))
    rw [Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀]
    exact_mod_cast period_pos.ne'
  intro x
  have split:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cont.intervalIntegrable (0:ℝ) x) (cont.intervalIntegrable x (x+PhysicalModes.period))
  have same:(∫s in x..x+PhysicalModes.period,field s)=(∫s in (0:ℝ)..PhysicalModes.period,field s):=by
    simpa only [zero_add] using p.intervalIntegral_add_eq x 0
  rw [same,total] at split
  change center-8*((∫s in 0..x+PhysicalModes.period,field s)-((x+PhysicalModes.period:ℝ):ℂ)*discarded)=
    center-8*((∫s in 0..x,field s)-(x:ℂ)*discarded)
  rw [←split,Complex.ofReal_add]
  ring

/-- Whenever a smooth elastic flow is launched at this explicit initial curve,
its actual angle in canonical coordinates satisfies the Fourier Picard equation. -/
theorem physical_orbit {J:Set ℝ} (D:SmoothPeriodicImmersion J) (conn:OrdConnected J) {a b:ℝ}
    (ha:a∈J) (hb:b∈J) (ab:a<b) (flow:∀t∈Ioo a b,∀x,D.frameNormal t x= -force (D.position t) x)
    (per:D.period=PhysicalModes.period) (start:D.position a=curve) :
    Nonempty (Realization D a b (fun x=>corrected (-discarded) (initialAngle x+Real.pi))) :=
  (of_reflected_primitive D conn ha hb ab flow diff (per ▸ raw_periodic referenceModes)
    discarded center start).2

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_lt_one
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.periodic
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.regular
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.physical_orbit
