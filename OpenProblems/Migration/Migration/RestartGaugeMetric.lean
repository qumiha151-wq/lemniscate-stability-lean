import Migration.RestartDuhamelNative

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

def radius (t:ℝ) := speed (D.position t) 0
def Uniform : Prop := ∀t∈J,∀s,speed (D.position t) s=radius D t
def turn (t s:ℝ) := radius D t*curvature (D.position t) s
def bend (t s:ℝ) := (radius D t)^2*curvatureGradient (D.position t) s
def drift (t s:ℝ) := (radius D t)^3*D.frameTangential t s
def primitive (t s:ℝ) := drift D t s+turn D t s*bend D t s
def stressDensity (t s:ℝ) := (bend D t s)^2-(turn D t s)^4/2

theorem radius_pos {t:ℝ} (ht:t∈J) : 0<radius D t := speed_pos (D.immersion t ht) 0

theorem radius_length (uniform:Uniform D) {t:ℝ} (ht:t∈J) :
    radius D t=(∫s in (0:ℝ)..D.period,speed (D.position t) s)/D.period := by
  rw [show speed (D.position t)=(fun _=>radius D t) from funext (uniform t ht),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [D.period_pos.ne']

theorem radius_hasDerivAt (t:ℝ) (ht:t∈J) :
    HasDerivAt (radius D) (deriv (radius D) t) t :=
  (D.speed_time_hasDerivAt ht 0).differentiableAt.hasDerivAt

theorem turn_deriv (uniform:Uniform D) {t:ℝ} (ht:t∈J) (s:ℝ) :
    HasDerivAt (turn D t) (bend D t s) s := by
  have d : HasDerivAt (curvature (D.position t))
      (speed (D.position t) s*curvatureGradient (D.position t) s) s :=
    hasDerivAt_speed_smul_arcDerivative (D.immersion t ht)
      ((curvature_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable (by simp)) s
  rw [uniform t ht] at d
  exact (d.const_mul (radius D t)).congr_deriv (by unfold bend;ring)

theorem bend_deriv (uniform:Uniform D) {t:ℝ} (ht:t∈J) (s:ℝ) :
    HasDerivAt (bend D t) ((radius D t)^3*curvatureSecond (D.position t) s) s := by
  have d : HasDerivAt (curvatureGradient (D.position t))
      (speed (D.position t) s*curvatureSecond (D.position t) s) s :=
    hasDerivAt_speed_smul_arcDerivative (D.immersion t ht)
      ((curvatureGradient_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable (by simp)) s
  rw [uniform t ht] at d
  exact (d.const_mul ((radius D t)^2)).congr_deriv (by ring)

/-- The material-speed derivative and actual normal velocity determine the
spatial derivative of the tangential speed in any uniform arclength family. -/
theorem drift_deriv (flow:D.HasElasticNormalVelocity) (uniform:Uniform D) {t:ℝ} (ht:t∈J) (s:ℝ) :
    HasDerivAt (drift D t) ((radius D t)^3*deriv (radius D) t-
      turn D t s*((radius D t)^3*force (D.position t) s)) s := by
  let A:=D.frameTangential t
  let γ:=D.position t
  have sp:=D.speed_time_hasDerivAt ht s
  have near : (fun r=>speed (D.position r) s)=ᶠ[𝓝 t] radius D := by
    filter_upwards [D.time_open.mem_nhds ht] with r hr
    exact uniform r hr s
  have dr:=sp.congr_of_eventuallyEq near.symm
  have metr:=dr.deriv
  rw [(D.velocityGradient_components ht s).1,flow t ht s,uniform t ht] at metr
  have da : HasDerivAt A (speed γ s*arcDerivative γ A s) s :=
    hasDerivAt_speed_smul_arcDerivative (D.immersion t ht)
      ((D.frameTangential_smooth ht).differentiable (by simp)) s
  change HasDerivAt A (speed (D.position t) s*arcDerivative (D.position t) (D.frameTangential t) s) s at da
  rw [uniform t ht] at da
  apply (da.const_mul ((radius D t)^3)).congr_deriv
  rw [metr]
  unfold turn
  ring

/-- The native primitive candidate obeys this derivative identity before
any choice of the additive constant in the tangential gauge. -/
theorem primitive_raw_deriv (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    {t:ℝ} (ht:t∈J) (s:ℝ) :
    HasDerivAt (primitive D t) (stressDensity D t s+(radius D t)^3*deriv (radius D) t) s := by
  apply ((drift_deriv D flow uniform ht s).add ((turn_deriv D uniform ht s).mul (bend_deriv D uniform ht s))).congr_deriv
  unfold stressDensity turn force
  ring

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.primitive_raw_deriv
