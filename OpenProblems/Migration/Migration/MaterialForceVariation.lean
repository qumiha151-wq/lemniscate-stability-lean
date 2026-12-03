import Migration.MaterialVelocityFrame

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

private theorem arc_of_spatial {γ : ℝ→ℂ} {f : ℝ→ℝ} {u v : ℝ} (reg : ∀x,deriv γ x≠0)
    (D : HasDerivAt f (speed γ u*v) u) : arcDerivative γ f u=v := by
  rw [arcDerivative,D.deriv,smul_eq_mul]
  field_simp [(speed_pos reg u).ne']

private def tangentGradientRate (γ : ℝ→ℂ) (a z : ℝ→ℝ) (u : ℝ) : ℝ :=
  scalarArcJet γ z 3 u+3*curvature γ u*curvatureGradient γ u*z u+
  (curvature γ u)^2*scalarArcJet γ z 1 u+a u*curvatureSecond γ u

private theorem material_gradient {t : ℝ} (ht : t∈I) (u : ℝ) :
    HasDerivAt (fun v=>curvatureGradient (C.position v) u)
      (tangentGradientRate (C.position t) (C.frameTangential t) (C.frameNormal t) u) t := by
  let γ:=C.position t
  let a:=C.frameTangential t
  let z:=C.frameNormal t
  let S:=scalarArcJet γ z
  let k:=curvature γ
  let p:=curvatureGradient γ
  let q:=curvatureSecond γ
  let g:=speed γ
  let a₁:=arcDerivative γ a
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have ds:=scalarArcJet_hasDerivAt sm reg (C.frameNormal_smooth ht)
  have da : HasDerivAt a (g u*a₁ u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((C.frameTangential_smooth ht).differentiable (by simp)) u
  have dk : HasDerivAt k (g u*p u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) u
  have dp : HasDerivAt p (g u*q u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvatureGradient_smooth sm reg).differentiable (by simp)) u
  have E : (fun w=>deriv (fun v=>curvature (C.position v) w) t) =
      fun w=>S 2 w+k w^2*z w+a w*p w := funext fun w=>(C.material_curvature_hasDerivAt ht w).deriv
  have comm:=C.material_arc_commutator (f:=fun v=>curvature (C.position v)) C.curvature_joint_smooth ht u
  rw [E] at comm
  have sp : arcDerivative γ (fun w=>S 2 w+k w^2*z w+a w*p w) u=
      S 3 u+2*k u*p u*z u+k u^2*S 1 u+a₁ u*p u+a u*q u := by
    apply arc_of_spatial reg
    apply (((ds 2 u).add ((dk.pow 2).mul (ds 0 u))).add (da.mul dp)).congr_deriv
    change g u*S 3 u+(2*k u^(2-1)*(g u*p u)*z u+k u^2*(g u*S 1 u))+
      (g u*a₁ u*p u+a u*(g u*q u))=g u*_
    ring
  apply comm.congr_deriv
  rw [sp]
  change S 3 u+2*k u*p u*z u+k u^2*S 1 u+a₁ u*p u+a u*q u+(k u*z u-a₁ u)*p u=
    S 3 u+3*k u*p u*z u+k u^2*S 1 u+a u*q u
  ring

/-- In any family of immersed curves the fixed-label force derivative is
the normal Jacobi spatial operator plus transport of the geometric force by
the actual tangential variation. -/
theorem material_force_hasDerivAt {t : ℝ} (ht : t∈I) (u : ℝ) :
    let γ:=C.position t
    HasDerivAt (fun v=>force (C.position v) u)
      (normalForceVariation γ (C.frameNormal t) u+
       C.frameTangential t u*arcDerivative γ (force γ) u) t := by
  let γ:=C.position t
  let a:=C.frameTangential t
  let z:=C.frameNormal t
  let S:=scalarArcJet γ z
  let k:=curvature γ
  let p:=curvatureGradient γ
  let q:=curvatureSecond γ
  let q₁:=arcDerivative γ q
  let g:=speed γ
  let a₁:=arcDerivative γ a
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have ds:=scalarArcJet_hasDerivAt sm reg (C.frameNormal_smooth ht)
  have da : HasDerivAt a (g u*a₁ u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((C.frameTangential_smooth ht).differentiable (by simp)) u
  have dk : HasDerivAt k (g u*p u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) u
  have dp : HasDerivAt p (g u*q u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvatureGradient_smooth sm reg).differentiable (by simp)) u
  have dq : HasDerivAt q (g u*q₁ u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvatureSecond_smooth sm reg).differentiable (by simp)) u
  have comm:=C.material_arc_commutator (f:=fun v=>curvatureGradient (C.position v))
    (C.arcDerivative_joint_smooth (f:=fun v=>curvature (C.position v)) C.curvature_joint_smooth) ht u
  have E : (fun w=>deriv (fun v=>curvatureGradient (C.position v) w) t)=tangentGradientRate γ a z :=
    funext fun w=>(C.material_gradient ht w).deriv
  rw [E] at comm
  have sp : arcDerivative γ (tangentGradientRate γ a z) u=
      S 4 u+3*(p u^2+k u*q u)*z u+5*k u*p u*S 1 u+k u^2*S 2 u+a₁ u*q u+a u*q₁ u := by
    apply arc_of_spatial reg
    have d0:=(ds 3 u).add (((dk.const_mul 3).mul dp).mul (ds 0 u))
    have d:=(d0.add ((dk.pow 2).mul (ds 1 u))).add (da.mul dq)
    apply d.congr_deriv
    change g u*S 4 u+((3*(g u*p u)*p u+3*k u*(g u*q u))*z u+3*k u*p u*(g u*S 1 u))+
      (2*k u^(2-1)*(g u*p u)*S 1 u+k u^2*(g u*S 2 u))+
      (g u*a₁ u*q u+a u*(g u*q₁ u))=g u*_
    ring
  have f₁ : arcDerivative γ (force γ) u=q₁ u+3*k u^2*p u/2 := by
    apply arc_of_spatial reg
    apply (dq.add ((dk.pow 3).div_const 2)).congr_deriv
    change g u*q₁ u+3*k u^(3-1)*(g u*p u)/2=g u*_
    ring
  have d:=comm.add (((C.material_curvature_hasDerivAt ht u).pow 3).div_const 2)
  apply d.congr_deriv
  rw [sp,f₁]
  change S 4 u+3*(p u^2+k u*q u)*z u+5*k u*p u*S 1 u+k u^2*S 2 u+a₁ u*q u+a u*q₁ u+
    (k u*z u-a₁ u)*q u+3*k u^(3-1)*(S 2 u+k u^2*z u+a u*p u)/2=
    S 4 u+(5/2)*k u^2*S 2 u+5*k u*p u*S 1 u+(3*p u^2+4*k u*q u+(3/2)*k u^4)*z u+
    a u*(q₁ u+3*k u^2*p u/2)
  ring

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.material_force_hasDerivAt
