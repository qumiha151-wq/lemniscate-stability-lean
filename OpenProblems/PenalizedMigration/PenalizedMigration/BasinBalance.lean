import PenalizedMigration.ChargePlane

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! A divergence in the positional velocity. Only two spatial derivatives
of the angle remain after averaging over any periodic slice. -/

def current (f : ℝ → ℝ) (m x : ℝ) : ℂ :=
  ((m - (iteratedDeriv 1 f x)^2 : ℝ) : ℂ)*direction (f x) -
    ((iteratedDeriv 2 f x:ℝ):ℂ)*(Complex.I*direction (f x))

def bulk (f : ℝ → ℝ) (m x : ℝ) : ℂ :=
  ((integralStress f x - AngleRecovery.average (integralStress f) + m*slide f x : ℝ) : ℂ)*
    direction (f x) + (((iteratedDeriv 1 f x)^3/2 : ℝ) : ℂ)*(Complex.I*direction (f x))

variable {f : ℝ → ℝ}

theorem current_deriv (sm : ContDiff ℝ ∞ f) (m x : ℝ) :
    HasDerivAt (current f m) (motion f m x - bulk f m x) x := by
  have q : HasDerivAt f (iteratedDeriv 1 f x) x := by
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 x
  have T := direction_rate q
  have v := (((diff_jet sm 1 x).pow 2).const_sub m).ofReal_comp.mul T
  have w := (diff_jet sm 2 x).ofReal_comp.mul (T.const_mul Complex.I)
  apply (v.sub w).congr_deriv
  change _ = (tangential f m x : ℂ)*direction (f x) +
    (perpendicular f m x : ℂ)*(Complex.I*direction (f x)) - _
  simp only [tangential,perpendicular,tangentRate,normalRate,bulk,Pi.pow_apply]
  push_cast
  linear_combination - ((iteratedDeriv 2 f x:ℝ):ℂ)*((iteratedDeriv 1 f x:ℝ):ℂ)*direction (f x) *
    Complex.I_mul_I

private theorem periodic_deriv {g : ℝ → ℝ} (p : Function.Periodic g period) :
    Function.Periodic (deriv g) period := by
  intro x
  rw [←deriv_comp_add_const]
  exact congrArg (fun k : ℝ → ℝ => deriv k x) (funext p)

theorem current_seam (p : Function.Periodic f period) (m : ℝ) :
    current f m period = current f m 0 := by
  have a : f period = f 0 := by simpa using p 0
  have b : deriv f period = deriv f 0 := by simpa using periodic_deriv p 0
  have c : deriv (deriv f) period = deriv (deriv f) 0 := by
    simpa using periodic_deriv (periodic_deriv p) 0
  simp only [current,iteratedDeriv_succ,iteratedDeriv_zero,a,b,c]

theorem balance (sm : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (m : ℝ)
    (cm : IntervalIntegrable (motion f m) volume 0 period)
    (cb : IntervalIntegrable (bulk f m) volume 0 period) :
    (∫ x in (0:ℝ)..period, motion f m x) = ∫ x in (0:ℝ)..period, bulk f m x := by
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => current_deriv sm m x) (cm.sub cb)
  rw [intervalIntegral.integral_sub cm cb,current_seam p,sub_self,sub_eq_zero] at v
  exact v

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.current_deriv
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.current_seam
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.balance
