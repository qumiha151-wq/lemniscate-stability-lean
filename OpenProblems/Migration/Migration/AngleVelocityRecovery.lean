import Migration.RestartGaugeComplex
import Migration.RestartDuhamelModes

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow PhysicalModes NativeGauge GeometricRate

def average (f:ℝ→ℝ) := (∫y in (0:ℝ)..period,f y)/period
def stress (f:ℝ→ℝ) (s:ℝ) := (iteratedDeriv 2 f s)^2-(iteratedDeriv 1 f s)^4/2
def integralStress (f:ℝ→ℝ) (s:ℝ) := ∫y in (0:ℝ)..s,stress f y-average (stress f)
def tangentRate (f:ℝ→ℝ) (s:ℝ) :=
  integralStress f s-average (integralStress f)-iteratedDeriv 1 f s*iteratedDeriv 2 f s
def normalRate (f:ℝ→ℝ) (s:ℝ) := -(iteratedDeriv 3 f s+(iteratedDeriv 1 f s)^3/2)
def velocity (f:ℝ→ℝ) (s:ℝ) : ℂ :=
  (tangentRate f s) • direction (f s)+(normalRate f s) • (Complex.I*direction (f s))

variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

theorem stress_of_lift (un:Uniform D) {t:ℝ} (ht:t∈J) {f:ℝ→ℝ} (sm:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s)) :
    stressDensity D t=stress f := by
  obtain ⟨v,w⟩:=lifted_jets D un ht f sm lift
  funext s
  rw [stressDensity,stress,v,w]

/-- The primitive's additive constant is fixed by the zero tangential mean. -/
theorem primitive_of_lift (flow:D.HasElasticNormalVelocity) (un:Uniform D) (hp:D.period=period)
    {t:ℝ} (ht:t∈J) {f:ℝ→ℝ} (sm:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s)) (zero:mean D (D.frameTangential t)=0) (s:ℝ) :
    primitive D t s=integralStress f s-average (integralStress f) := by
  let p:=primitive D t
  have d (x:ℝ) : HasDerivAt p (stress f x-average (stress f)) x := by
    have h:=primitive_deriv D flow un ht x
    rw [stress_of_lift D un ht sm lift] at h
    simpa only [p,mean,average,hp] using h
  have cs:Continuous (stress f):=((sm.continuous_iteratedDeriv (m:=2) (by decide)).pow 2).sub
    (((sm.continuous_iteratedDeriv (m:=1) (by decide)).pow 4).div_const 2)
  have ip (x:ℝ):integralStress f x=p x-p 0:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=x) (fun y _=>d y) ((cs.sub continuous_const).intervalIntegrable ..)
  have cp:Continuous p:=continuous_iff_continuousAt.mpr (fun x=>(d x).continuousAt)
  have mp:average p=0:=by
    have h:=mean_primitive D un ht
    rw [zero,mul_zero] at h
    simpa only [mean,average,hp,p] using h
  have av : average (integralStress f)=average p-p 0 := by
    rw [show integralStress f=fun y=>p y-p 0 from funext ip]
    dsimp only [average]
    rw [intervalIntegral.integral_sub (cp.intervalIntegrable ..) (intervalIntegrable_const),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [period_pos.ne']
  change p s=_
  rw [av,mp,ip]
  ring

/-- The tangent angle alone gives the two dimensionless components of
the true velocity at each material point in the normalized gauge. -/
theorem frame_from_angle (flow:D.HasElasticNormalVelocity) (un:Uniform D) (hp:D.period=period)
    {t:ℝ} (ht:t∈J) {f:ℝ→ℝ} (sm:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s)) (zero:mean D (D.frameTangential t)=0) (s:ℝ) :
    (radius D t)^3*D.frameTangential t s=tangentRate f s ∧
    (radius D t)^3*D.frameNormal t s=normalRate f s := by
  obtain ⟨v,w⟩:=lifted_jets D un ht f sm lift
  have p:=primitive_of_lift D flow un hp ht sm lift zero s
  rw [primitive,drift,v,w] at p
  have dw : HasDerivAt (bend D t) (iteratedDeriv 3 f s) s := by
    rw [w,show iteratedDeriv 3 f=deriv (iteratedDeriv 2 f) from iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv 2 (by decide) s).hasDerivAt
  have dd:=(bend_deriv D un ht s).unique dw
  have dv:=congrFun v s
  change radius D t*curvature (D.position t) s=iteratedDeriv 1 f s at dv
  constructor
  · unfold tangentRate
    linarith only [p]
  · rw [flow t ht s,force,normalRate,←dd,←dv]
    ring

theorem velocity_of_lift (flow:D.HasElasticNormalVelocity) (un:Uniform D) (hp:D.period=period)
    {t:ℝ} (ht:t∈J) {f:ℝ→ℝ} (sm:ContDiff ℝ 4 f)
    (lift:∀s,tangent (D.position t) s=direction (f s)) (zero:mean D (D.frameTangential t)=0) (s:ℝ) :
    (radius D t)^3 • D.velocity t s=velocity f s := by
  obtain ⟨T,N⟩:=frame_from_angle D flow un hp ht sm lift zero s
  have h:=complex_unit_frame_decomposition (tangent_unit (D.immersion t ht) s) (D.velocity t s)
  change D.velocity t s=D.frameTangential t s • tangent (D.position t) s+
    D.frameNormal t s • (Complex.I*tangent (D.position t) s) at h
  calc
    _=(radius D t)^3 • (D.frameTangential t s • tangent (D.position t) s+
        D.frameNormal t s • (Complex.I*tangent (D.position t) s)):=congrArg ((radius D t)^3 • ·) h
    _=velocity f s := by rw [smul_add,smul_smul,smul_smul,T,N,lift,velocity]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.velocity_of_lift
