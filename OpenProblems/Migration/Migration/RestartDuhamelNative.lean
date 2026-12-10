import Migration.RestartDuhamelGeometricRate

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.GeometricRate
open Flow RestartTube

/-- Express the gradient of the physical elastic force in uniform arclength.
Here v,w,j,k are the first through fourth angular spatial derivatives. -/
theorem force_gradient {γ T:ℝ→ℂ} {v w j k:ℝ→ℝ} {ρ:ℝ}
    (slice:AngularSlice γ T v w ρ) (dw:∀s,HasDerivAt w (j s) s)
    (dj:∀s,HasDerivAt j (k s) s) (s:ℝ) :
    arcDerivative γ (force γ) s=(k s+3*(v s)^2*w s/2)/ρ^4 := by
  have sp (u:ℝ) : speed γ u=ρ := by
    rw [speed,slice.velocity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos slice.radius,
      slice.unit,mul_one]
  have cg : curvatureGradient γ=fun u=>w u/ρ^2 := funext (fun u=>(slice.components u).2)
  have f : force γ=fun u=>(j u+(v u)^3/2)/ρ^3 := by
    funext u
    rw [force,curvatureSecond,arcDerivative,cg,sp,((dw u).div_const (ρ^2)).deriv,(slice.components u).1]
    simp only [smul_eq_mul]
    ring
  have df : HasDerivAt (fun u=>(j u+(v u)^3/2)/ρ^3)
      ((k s+3*(v s)^2*w s/2)/ρ^3) s :=
    (((dj s).add (((slice.turnDeriv s).pow 3).div_const 2)).div_const (ρ^3)).congr_deriv (by ring)
  rw [arcDerivative,sp,f,df.deriv]
  simp only [smul_eq_mul]
  ring

/-- At any geometric slice in the chosen tangential gauge, pull the true
angular velocity back through the native clock, including the ρ⁴ factor. -/
theorem native_angle_rate {J:Set ℝ} (D:SmoothPeriodicImmersion J)
    (flow:D.HasElasticNormalVelocity) {θ:ℝ→ℝ→ℝ}
    (lift:∀r∈J,∀x,tangent (D.position r) x=direction (θ r x))
    {τ:ℝ} {clock:ℝ→ℝ} (ht:clock τ∈J) (x:ℝ)
    (diff:DifferentiableAt ℝ (fun r=>θ r x) (clock τ))
    {ρ:ℝ} {T:ℝ→ℂ} {v w j k:ℝ→ℝ} {primitive:ℝ}
    (slice:AngularSlice (D.position (clock τ)) T v w ρ) (dw:∀s,HasDerivAt w (j s) s)
    (dj:∀s,HasDerivAt j (k s) s) (dc:HasDerivAt clock (ρ^4) τ)
    (gauge:D.frameTangential (clock τ) x=(primitive-v x*w x)/ρ^3) :
    HasDerivAt (fun r=>θ (clock r) x)
      (-(k x)-(5/2)*(v x)^2*w x+v x*primitive) τ := by
  have d:= (physical_angle_rate D flow lift ht x diff).comp τ dc
  apply d.congr_deriv
  rw [(slice.components x).1,gauge,force_gradient slice dw dj]
  field_simp [slice.radius.ne']
  ring

end MigrationGeometry.RestartDuhamel.GeometricRate
#print axioms MigrationGeometry.RestartDuhamel.GeometricRate.native_angle_rate
