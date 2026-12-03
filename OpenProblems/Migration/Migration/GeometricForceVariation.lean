import Migration.NormalPathVariation
import Migration.NormalJacobiTwoDerivatives

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

/-- Iterated derivatives in the actual arclength metric of the immersion. -/
def scalarArcJet (γ : ℝ→ℂ) (z : ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0 => z
  | n+1 => arcDerivative γ (scalarArcJet γ z n)

theorem scalarArcJet_smooth {γ : ℝ→ℂ} {z : ℝ→ℝ} (sm : ContDiff ℝ ∞ γ)
    (reg : ∀x,deriv γ x≠0) (cz : ContDiff ℝ ∞ z) (n : ℕ) :
    ContDiff ℝ ∞ (scalarArcJet γ z n) := by
  induction n with
  | zero => exact cz
  | succ n ih => exact arcDerivative_smooth sm reg ih

theorem scalarArcJet_hasDerivAt {γ : ℝ→ℂ} {z : ℝ→ℝ} (sm : ContDiff ℝ ∞ γ)
    (reg : ∀x,deriv γ x≠0) (cz : ContDiff ℝ ∞ z) (n : ℕ) (u : ℝ) :
    HasDerivAt (scalarArcJet γ z n) (speed γ u*scalarArcJet γ z (n+1) u) u :=
  hasDerivAt_speed_smul_arcDerivative reg ((scalarArcJet_smooth sm reg cz n).differentiable (by simp)) u

def normalForceVariation (γ : ℝ→ℂ) (z : ℝ→ℝ) (u : ℝ) : ℝ :=
  let k:=curvature γ u
  let k₁:=curvatureGradient γ u
  let k₂:=curvatureSecond γ u
  let J:=scalarArcJet γ z
  J 4 u+(5/2)*k^2*J 2 u+5*k*k₁*J 1 u+(3*k₁^2+4*k*k₂+(3/2)*k^4)*z u

namespace SmoothPeriodicImmersion
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I) {Z : ℝ→ℝ→ℝ}

theorem normalPath_scalar_frame (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) :
    Z t=fun u=>inner ℝ (C.velocity t u) (normal (C.position t) u) := by
  funext u
  have h:=(C.position_time_hasDerivAt ht u).unique (path t ht u)
  rw [h,real_inner_smul_left,real_inner_self_eq_norm_sq,normal_unit (C.immersion t ht)]
  ring

theorem normalPath_scalar_smooth (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) :
    ContDiff ℝ ∞ (Z t) := by
  rw [C.normalPath_scalar_frame path ht]
  exact (C.velocity_slice_smooth ht).inner ℝ (normal_smooth (C.position_slice_smooth ht) (C.immersion t ht))

theorem normalPath_scalar_periodic (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) :
    Function.Periodic (Z t) C.period := by
  rw [C.normalPath_scalar_frame path ht]
  intro u
  simp only [C.velocity_periodic ht u,normal_periodic (C.position_slice_smooth ht) (C.periodic t ht) u]

private theorem velocityGradientNormal_path (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) :
    C.velocityGradientNormal t=scalarArcJet (C.position t) (Z t) 1 := by
  let γ:=C.position t
  have hv : C.velocity t=fun u=>Z t u • normal γ u := funext fun u=>
    (C.position_time_hasDerivAt ht u).unique (path t ht u)
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  funext u
  have dz:=((C.normalPath_scalar_smooth path ht).differentiable (by simp) u).hasDerivAt
  have dn : HasDerivAt (normal γ) ((-(speed γ u*curvature γ u)) • tangent γ u) u := by
    simpa only [Complex.real_smul,Complex.ofReal_neg] using normal_hasDerivAt sm reg u
  have dv:=dz.smul dn
  change HasDerivAt (fun y=>Z t y • normal γ y) _ u at dv
  change inner ℝ (arcDerivative γ (C.velocity t) u) (normal γ u)=arcDerivative γ (Z t) u
  rw [hv]
  simp only [arcDerivative,dv.deriv,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    normal_unit (γ:=γ) reg,tangent_normal_orthogonal,smul_eq_mul]
  ring

/-- Variation of the actual arclength derivative of a scalar field, with
normal velocity Z, in fixed material coordinates. -/
theorem normalPath_arc_commutator (path : C.IsNormalPath Z) {f : ℝ→ℝ→ℝ}
    (smooth : ContDiffOn ℝ ∞ (fun q : ℝ×ℝ=>f q.1 q.2) (I ×ˢ (univ : Set ℝ)))
    {t : ℝ} (ht : t∈I) (u : ℝ) :
    HasDerivAt (fun v=>arcDerivative (C.position v) (f v) u)
      (arcDerivative (C.position t) (fun w=>deriv (fun v=>f v w) t) u+
        curvature (C.position t) u*Z t u*arcDerivative (C.position t) (f t) u) t := by
  have df:=joint_smooth_time_hasDerivAt C.time_open
    (f:=fun v=>deriv (f v)) (joint_smooth_deriv_space C.time_open smooth) ht u
  rw [actual_time_space_deriv_commute C.time_open smooth ht u] at df
  have ds:=C.speed_normalPath_hasDerivAt path ht u
  have gp:=(speed_pos (C.immersion t ht) u).ne'
  convert! (ds.inv gp).mul df using 1
  simp only [arcDerivative,smul_eq_mul,Pi.inv_apply]
  field_simp [gp]
  ring

theorem normalPath_curvature_rate (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) (u : ℝ) :
    let γ:=C.position t
    HasDerivAt (fun v=>curvature (C.position v) u)
      (scalarArcJet γ (Z t) 2 u+(curvature γ u)^2*Z t u) t := by
  let γ:=C.position t
  have h:=C.curvature_metric_time_identity ht u
  rw [(C.speed_normalPath_hasDerivAt path ht u).deriv,C.velocityGradientNormal_path path ht] at h
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have dz:=scalarArcJet_hasDerivAt sm reg (C.normalPath_scalar_smooth path ht) 1 u
  rw [dz.deriv] at h
  apply (joint_smooth_time_hasDerivAt C.time_open (f:=fun v=>curvature (C.position v))
    C.curvature_joint_smooth ht u).congr_deriv
  apply mul_left_cancel₀ (speed_pos reg u).ne'
  linear_combination h

private theorem spatial_arc_from_rate {γ : ℝ→ℂ} {f : ℝ→ℝ} {u h : ℝ}
    (reg : ∀v,deriv γ v≠0) (df : HasDerivAt f (speed γ u*h) u) :
    arcDerivative γ f u=h := by
  rw [arcDerivative,df.deriv,smul_eq_mul]
  field_simp [(speed_pos reg u).ne']

private def gradientRate (γ : ℝ→ℂ) (z : ℝ→ℝ) (u : ℝ) : ℝ :=
  scalarArcJet γ z 3 u+3*curvature γ u*curvatureGradient γ u*z u+
    (curvature γ u)^2*scalarArcJet γ z 1 u

private theorem gradient_rate (path : C.IsNormalPath Z) {t : ℝ} (ht : t∈I) (u : ℝ) :
    HasDerivAt (fun v=>curvatureGradient (C.position v) u) (gradientRate (C.position t) (Z t) u) t := by
  let γ:=C.position t
  let z:=Z t
  let k:=curvature γ
  let J:=scalarArcJet γ z
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have dj:=scalarArcJet_hasDerivAt sm reg (C.normalPath_scalar_smooth path ht)
  have dk:=hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) u
  have comm:=C.normalPath_arc_commutator path (f:=fun v=>curvature (C.position v)) C.curvature_joint_smooth ht u
  have ev : (fun w=>deriv (fun v=>curvature (C.position v) w) t) =
      fun w=>J 2 w+(k w)^2*z w := funext fun w=>(C.normalPath_curvature_rate path ht w).deriv
  rw [ev] at comm
  have d:= (dj 2 u).add ((dk.pow 2).mul (dj 0 u))
  have spatial : arcDerivative γ (fun w=>J 2 w+(k w)^2*z w) u =
      J 3 u+2*k u*curvatureGradient γ u*z u+(k u)^2*J 1 u := by
    apply spatial_arc_from_rate reg
    apply d.congr_deriv
    change speed γ u*J 3 u+(2*k u^(2-1)*(speed γ u*curvatureGradient γ u)*z u+
      k u^2*(speed γ u*J 1 u))=_
    ring
  apply comm.congr_deriv
  rw [spatial]
  change _ = J 3 u+3*k u*curvatureGradient γ u*z u+k u^2*J 1 u
  change J 3 u+2*k u*curvatureGradient γ u*z u+k u^2*J 1 u+
    k u*z u*curvatureGradient γ u=_
  ring

/-- The material first variation of the geometric elastic force through
actual smooth immersions. Normality alone determines the scalar field and
all four of its spatial derivatives. -/
theorem normalPath_force_hasDerivAt (path : C.IsNormalPath Z)
    {t : ℝ} (ht : t∈I) (u : ℝ) :
    HasDerivAt (fun v=>force (C.position v) u) (normalForceVariation (C.position t) (Z t) u) t := by
  let γ:=C.position t
  let z:=Z t
  let J:=scalarArcJet γ z
  let k:=curvature γ
  let p:=curvatureGradient γ
  let q:=curvatureSecond γ
  let g:=speed γ
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have dj:=scalarArcJet_hasDerivAt sm reg (C.normalPath_scalar_smooth path ht)
  have dk : HasDerivAt k (g u*p u) u :=
    hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) u
  have dp : HasDerivAt p (g u*q u) u :=
    hasDerivAt_speed_smul_arcDerivative reg ((curvatureGradient_smooth sm reg).differentiable (by simp)) u
  have comm:=C.normalPath_arc_commutator path (f:=fun v=>curvatureGradient (C.position v))
    (C.arcDerivative_joint_smooth (f:=fun v=>curvature (C.position v)) C.curvature_joint_smooth) ht u
  have eqn : (fun w=>deriv (fun v=>curvatureGradient (C.position v) w) t)=gradientRate γ z :=
    funext fun w=>(C.gradient_rate path ht w).deriv
  rw [eqn] at comm
  have spatial : arcDerivative γ (gradientRate γ z) u =
      J 4 u+3*(p u^2+k u*q u)*z u+5*k u*p u*J 1 u+(k u)^2*J 2 u := by
    apply spatial_arc_from_rate reg
    have d:=((dj 3 u).add ((((dk.const_mul 3).mul dp).mul (dj 0 u)))).add ((dk.pow 2).mul (dj 1 u))
    apply d.congr_deriv
    change g u*J 4 u+((3*(g u*p u)*p u+3*k u*(g u*q u))*z u+3*k u*p u*(g u*J 1 u))+
      (2*k u^(2-1)*(g u*p u)*J 1 u+k u^2*(g u*J 2 u))=_
    change _ = g u*(J 4 u+3*(p u^2+k u*q u)*z u+5*k u*p u*J 1 u+k u^2*J 2 u)
    ring
  have total:=comm.add (((C.normalPath_curvature_rate path ht u).pow 3).div_const 2)
  apply total.congr_deriv
  rw [spatial]
  change J 4 u+3*(p u^2+k u*q u)*z u+5*k u*p u*J 1 u+k u^2*J 2 u+k u*z u*q u+
    3*(k u)^(3-1)*(J 2 u+k u^2*z u)/2 =
    J 4 u+(5/2)*k u^2*J 2 u+5*k u*p u*J 1 u+(3*p u^2+4*k u*q u+(3/2)*k u^4)*z u
  ring

end SmoothPeriodicImmersion
end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.normalPath_force_hasDerivAt
