import Migration.GaugedMaterialJacobi
import Migration.EquiarclengthTube
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.GeometricRate
open Flow

/-- Direction of a lifted real tangent angle. -/
def direction (a:ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

private theorem direction_deriv {f:ℝ→ℝ} {s d:ℝ} (df:HasDerivAt f d s) :
    HasDerivAt (fun r=>direction (f r)) ((d:ℂ)*Complex.I*direction (f s)) s := by
  exact ((df.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by unfold direction;ring)

/-- The angle of an actual smooth immersion with elastic normal speed
inherits its physical time derivative from the rotating unit normal. -/
theorem physical_angle_rate {J:Set ℝ} (D:SmoothPeriodicImmersion J)
    (flow:D.HasElasticNormalVelocity) {θ:ℝ→ℝ→ℝ}
    (lift:∀r∈J,∀x,tangent (D.position r) x=direction (θ r x))
    {t:ℝ} (ht:t∈J) (x:ℝ) (diff:DifferentiableAt ℝ (fun r=>θ r x) t) :
    HasDerivAt (fun r=>θ r x)
      (curvature (D.position t) x*D.frameTangential t x-
        arcDerivative (D.position t) (force (D.position t)) x) t := by
  let a:=deriv (fun r=>θ r x) t
  let T:=tangent (D.position t) x
  let q:=arcDerivative (D.position t) (force (D.position t)) x -
    curvature (D.position t) x*D.frameTangential t x
  have matchN : (fun r=>normal (D.position r) x) =ᶠ[𝓝 t]
      (fun r=>Complex.I*direction (θ r x)) := by
    filter_upwards [D.time_open.mem_nhds ht] with r hr
    rw [normal,lift r hr]
  have dN:=((direction_deriv diff.hasDerivAt).const_mul Complex.I).congr_of_eventuallyEq matchN
  have eq:=dN.unique (D.physical_normal_rotation flow ht x)
  have ar : (-(a:ℂ))*T=(q:ℂ)*T := by
    change Complex.I*((a:ℂ)*Complex.I*direction (θ t x))=(q:ℂ)*T at eq
    rw [←lift t ht x] at eq
    change Complex.I*((a:ℂ)*Complex.I*T)=(q:ℂ)*T at eq
    linear_combination eq - ((a:ℂ)*T)*Complex.I_mul_I
  have ne : T≠0 := norm_ne_zero_iff.mp (by rw [show ‖T‖=1 from tangent_unit (D.immersion t ht) x];norm_num)
  have sign := congrArg Complex.re (mul_right_cancel₀ ne ar)
  apply diff.hasDerivAt.congr_deriv
  change a=_
  change -a=q at sign
  dsimp only [q] at sign
  linarith only [sign]

end MigrationGeometry.RestartDuhamel.GeometricRate
#print axioms MigrationGeometry.RestartDuhamel.GeometricRate.physical_angle_rate
