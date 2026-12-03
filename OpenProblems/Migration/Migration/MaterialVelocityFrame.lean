import Migration.PhysicalSlabLoad

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

def frameTangential (t u : ℝ) := inner ℝ (C.velocity t u) (tangent (C.position t) u)
def frameNormal (t u : ℝ) := inner ℝ (C.velocity t u) (normal (C.position t) u)

theorem frameTangential_smooth {t : ℝ} (ht : t∈I) : ContDiff ℝ ∞ (C.frameTangential t) :=
  (C.velocity_slice_smooth ht).inner ℝ (tangent_smooth (C.position_slice_smooth ht) (C.immersion t ht))

theorem frameNormal_smooth {t : ℝ} (ht : t∈I) : ContDiff ℝ ∞ (C.frameNormal t) :=
  (C.velocity_slice_smooth ht).inner ℝ (normal_smooth (C.position_slice_smooth ht) (C.immersion t ht))

theorem frameNormal_periodic {t : ℝ} (ht : t∈I) : Function.Periodic (C.frameNormal t) C.period := by
  intro u
  simp only [frameNormal,C.velocity_periodic ht u,normal_periodic (C.position_slice_smooth ht) (C.periodic t ht) u]

theorem velocityGradient_components {t : ℝ} (ht : t∈I) (u : ℝ) :
    C.velocityGradientTangent t u=
      arcDerivative (C.position t) (C.frameTangential t) u-curvature (C.position t) u*C.frameNormal t u ∧
    C.velocityGradientNormal t u=
      arcDerivative (C.position t) (C.frameNormal t) u+curvature (C.position t) u*C.frameTangential t u := by
  let γ:=C.position t
  let g:=speed γ u
  let k:=curvature γ u
  let T:=tangent γ u
  let N:=normal γ u
  let V:=C.velocity t
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have gp : g≠0:=(speed_pos reg u).ne'
  have dv : HasDerivAt V (g • arcDerivative γ V u) u :=
    hasDerivAt_speed_smul_arcDerivative reg ((C.velocity_slice_smooth ht).differentiable (by simp)) u
  have dt : HasDerivAt (tangent γ) ((g*k) • N) u := by
    simpa only [Complex.real_smul] using tangent_hasDerivAt sm reg u
  have dn : HasDerivAt (normal γ) ((-(g*k)) • T) u := by
    simpa only [Complex.real_smul,Complex.ofReal_neg] using normal_hasDerivAt sm reg u
  have a : HasDerivAt (C.frameTangential t) _ u:=dv.inner ℝ dt
  have z : HasDerivAt (C.frameNormal t) _ u:=dv.inner ℝ dn
  constructor
  · change inner ℝ (arcDerivative γ V u) T=g⁻¹*deriv (C.frameTangential t) u-k*inner ℝ (V u) N
    rw [a.deriv,real_inner_smul_left,real_inner_smul_right]
    field_simp [gp]
    ring
  · change inner ℝ (arcDerivative γ V u) N=g⁻¹*deriv (C.frameNormal t) u+k*inner ℝ (V u) T
    rw [z.deriv,real_inner_smul_left,real_inner_smul_right]
    field_simp [gp]
    ring

/-- The fixed-label derivative of a scalar arclength derivative, for an
arbitrary velocity with its true normal and tangential components. -/
theorem material_arc_commutator {f : ℝ→ℝ→ℝ}
    (smooth : ContDiffOn ℝ ∞ (fun q : ℝ×ℝ=>f q.1 q.2) (I×ˢ(univ:Set ℝ)))
    {t : ℝ} (ht : t∈I) (u : ℝ) :
    let γ:=C.position t
    HasDerivAt (fun v=>arcDerivative (C.position v) (f v) u)
      (arcDerivative γ (fun w=>deriv (fun v=>f v w) t) u+
       (curvature γ u*C.frameNormal t u-arcDerivative γ (C.frameTangential t) u)*arcDerivative γ (f t) u) t := by
  have df:=joint_smooth_time_hasDerivAt C.time_open
    (f:=fun v=>deriv (f v)) (joint_smooth_deriv_space C.time_open smooth) ht u
  rw [actual_time_space_deriv_commute C.time_open smooth ht u] at df
  have ds:=C.speed_time_hasDerivAt ht u
  rw [(C.velocityGradient_components ht u).1] at ds
  have gp:=(speed_pos (C.immersion t ht) u).ne'
  convert! (ds.inv gp).mul df using 1
  simp only [arcDerivative,smul_eq_mul,Pi.inv_apply]
  field_simp [gp]
  ring

theorem material_curvature_hasDerivAt {t : ℝ} (ht : t∈I) (u : ℝ) :
    let γ:=C.position t
    HasDerivAt (fun v=>curvature (C.position v) u)
      (scalarArcJet γ (C.frameNormal t) 2 u+(curvature γ u)^2*C.frameNormal t u+
        C.frameTangential t u*curvatureGradient γ u) t := by
  let γ:=C.position t
  let a:=C.frameTangential t
  let z:=C.frameNormal t
  let k:=curvature γ
  let p:=curvatureGradient γ
  let g:=speed γ
  let S:=scalarArcJet γ z
  have sm:=C.position_slice_smooth ht
  have reg:=C.immersion t ht
  have ev : C.velocityGradientNormal t=fun w=>S 1 w+k w*a w :=
    funext fun w=>(C.velocityGradient_components ht w).2
  have dz:=scalarArcJet_hasDerivAt sm reg (C.frameNormal_smooth ht) 1 u
  have da : HasDerivAt a (g u*arcDerivative γ a u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((C.frameTangential_smooth ht).differentiable (by simp)) u
  have dk : HasDerivAt k (g u*p u) u:=
    hasDerivAt_speed_smul_arcDerivative reg ((curvature_smooth sm reg).differentiable (by simp)) u
  have D:=dz.add (dk.mul da)
  change HasDerivAt (fun w=>S 1 w+k w*a w) _ u at D
  have H:=C.curvature_metric_rate_identity ht u
  rw [ev,D.deriv,(C.velocityGradient_components ht u).1] at H
  apply (joint_smooth_time_hasDerivAt C.time_open (f:=fun v=>curvature (C.position v))
    C.curvature_joint_smooth ht u).congr_deriv
  apply mul_left_cancel₀ (speed_pos reg u).ne'
  change g u*deriv (fun v=>curvature (C.position v) u) t+
    k u*(g u*(arcDerivative γ a u-k u*z u))=
      g u*S 2 u+(g u*p u*a u+k u*(g u*arcDerivative γ a u)) at H
  change g u*deriv (fun v=>curvature (C.position v) u) t =g u*(S 2 u+k u^2*z u+a u*p u)
  linear_combination H

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.material_curvature_hasDerivAt
