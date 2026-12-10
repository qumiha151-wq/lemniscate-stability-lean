import Migration.MaterialAnglePeriod

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow GeometricRate
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

/-- A differentiable lift at launch already determines its derivative through
the physical speed and curvature. No separately provided curvature data are needed. -/
theorem initial_angle_deriv {a:ℝ} (ha:a∈J) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (lift:∀s,tangent (D.position a) s=direction (φ s)) (s:ℝ) :
    HasDerivAt φ (density D a s) s := by
  let T:=tangent (D.position a) s
  have nz:T≠0:=norm_ne_zero_iff.mp (by rw [show ‖T‖=1 from tangent_unit (D.immersion a ha) s];norm_num)
  have derivDir : HasDerivAt (fun x=>direction (φ x)) (((deriv φ s:ℝ):ℂ)*(Complex.I*T)) s := by
    apply (((diff s).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp).congr_deriv
    dsimp only [T]
    rw [lift]
    unfold direction
    ring
  rw [show (fun x=>direction (φ x))=tangent (D.position a) from (funext lift).symm] at derivDir
  have eq:=derivDir.unique (tangent_hasDerivAt (D.position_slice_smooth ha) (D.immersion a ha) s)
  change ((deriv φ s:ℝ):ℂ)*(Complex.I*T)=(density D a s:ℂ)*(Complex.I*T) at eq
  have realEq:=Complex.ofReal_injective (mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero nz) eq)
  exact (diff s).hasDerivAt.congr_deriv realEq

theorem angle_at_launch {a:ℝ} (ha:a∈J) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (lift:∀s,tangent (D.position a) s=direction (φ s)) (x:ℝ) :
    angle D a (φ 0) a x=φ x := by
  have c:Continuous (density D a):=(joint_smooth_space_slice (density_smooth D) ha).continuous
  have arc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (fun s _=>initial_angle_deriv D ha diff lift s) (c.intervalIntegrable ..)
  simp only [angle,intervalIntegral.integral_same,add_zero,arc]
  ring

theorem zero_of_initial_periodic {a:ℝ} (ha:a∈J) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (lift:∀s,tangent (D.position a) s=direction (φ s)) (per:Function.Periodic φ D.period) :
    (∫s in 0..D.period,density D a s)=0 := by
  have c:Continuous (density D a):=(joint_smooth_space_slice (density_smooth D) ha).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>initial_angle_deriv D ha diff lift s)
    (c.intervalIntegrable ..),show φ D.period=φ 0 by simpa using per 0,sub_self]

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.angle_at_launch
