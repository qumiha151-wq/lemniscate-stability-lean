import Migration.MaterialJacobiTransport

noncomputable section
open Set Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

/-- Both mixed actual partials exist on an open rectangle and agree. -/
theorem common_mixed_velocity {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J)
    {f : ℝ→ℝ→ℂ} (smooth : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>f z.1 z.2) (I ×ˢ J))
    {r t : ℝ} (hr : r∈I) (ht : t∈J) : ∃W : ℂ,
    HasDerivAt (fun v=>deriv (fun a=>f a v) r) W t ∧ HasDerivAt (fun a=>deriv (f a) t) W r := by
  let F : ℝ×ℝ→ℂ:=fun z=>f z.1 z.2
  have op:=oi.prod oj
  have df (z : ℝ×ℝ) (hz : z∈I×ˢJ) : DifferentiableAt ℝ F z :=
    (smooth.differentiableOn (by simp) z hz).differentiableAt (op.mem_nhds hz)
  have d₁ : ContDiffOn ℝ ∞ (partialTime F) (I×ˢJ) :=
    (smooth.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
  have d₂ : ContDiffOn ℝ ∞ (partialSpace F) (I×ˢJ) :=
    (smooth.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
  have pair : (r,t)∈I×ˢJ:=⟨hr,ht⟩
  have s₁:=(d₁.differentiableOn (by simp) (r,t) pair).differentiableAt (op.mem_nhds pair)
  have s₂:=(d₂.differentiableOn (by simp) (r,t) pair).differentiableAt (op.mem_nhds pair)
  have eq₁ : (fun v=>deriv (fun a=>f a v) r) =ᶠ[𝓝 t] (fun v=>partialTime F (r,v)) := by
    filter_upwards [oj.mem_nhds ht] with v hv using deriv_time_eq_partialTime (df (r,v) ⟨hr,hv⟩)
  have eq₂ : (fun a=>deriv (f a) t) =ᶠ[𝓝 r] (fun a=>partialSpace F (a,t)) := by
    filter_upwards [oi.mem_nhds hr] with a ha using deriv_space_eq_partialSpace (df (a,t) ⟨ha,ht⟩)
  refine ⟨partialTime (partialSpace F) (r,t),?_,?_⟩
  · rw [actual_partials_commute ((smooth (r,t) pair).contDiffAt (op.mem_nhds pair) |>.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
    exact (s₁.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))).congr_of_eventuallyEq eq₁
  · have ds : HasDerivAt (fun a=>partialSpace F (a,t)) (partialTime (partialSpace F) (r,t)) r :=
      by
        have d : HasFDerivAt (partialSpace F) (fderiv ℝ (partialSpace F) (r,t)) (r,t):=s₂.hasFDerivAt
        have p:=d.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
        exact p
    exact ds.congr_of_eventuallyEq eq₂

namespace SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- The elastic evolution equation with arbitrary tangential velocity. -/
def HasElasticNormalVelocity (D : SmoothPeriodicImmersion J) : Prop :=
  ∀t∈J,∀u,D.frameNormal t u= -force (D.position t) u

theorem physical_normal_rotation (D : SmoothPeriodicImmersion J) (flow : D.HasElasticNormalVelocity)
    {t : ℝ} (ht : t∈J) (u : ℝ) :
    let γ:=D.position t
    HasDerivAt (fun v=>normal (D.position v) u)
      ((arcDerivative γ (force γ) u-curvature γ u*D.frameTangential t u) • tangent γ u) t := by
  let γ:=D.position t
  have sk : D.frameNormal t=fun x=>-force γ x:=funext (flow t ht)
  have d:=(((force_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable
    (by simp) u).hasDerivAt.neg)
  change HasDerivAt (fun x=>-force γ x) _ u at d
  have nega : arcDerivative γ (D.frameNormal t) u= -arcDerivative γ (force γ) u := by
    rw [sk,arcDerivative,d.deriv]
    change (speed γ u)⁻¹*(-deriv (force γ) u)= -((speed γ u)⁻¹*deriv (force γ) u)
    ring
  have grad:= (D.velocityGradient_components ht u).2
  change D.velocityGradientNormal t u=arcDerivative γ (D.frameNormal t) u+
    curvature γ u*D.frameTangential t u at grad
  rw [nega] at grad
  have signed : -(D.velocityGradientNormal t u)=arcDerivative γ (force γ) u-curvature γ u*D.frameTangential t u := by
    rw [grad]; ring
  have sn:=D.normal_time_hasDerivAt ht u
  change HasDerivAt (fun v=>normal (D.position v) u)
    ((arcDerivative γ (force γ) u-curvature γ u*D.frameTangential t u) • tangent γ u) t
  rw [←signed]
  simpa only [Complex.real_smul,Complex.ofReal_neg] using sn

/-- Arbitrary tangential motion in both time directions. Only the normal
projection of the physical velocity is prescribed. -/
theorem launchNormal_gauged_hasDerivAt (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).HasElasticNormalVelocity)
    {r t : ℝ} (hr : r∈I) (ht : t∈J) {P : ℝ} (pos : 0<P)
    (period : ∀a∈I,Function.Periodic ((B a).position t) P) (u : ℝ) :
    let γ:=(B r).position t
    let Z:=launchNormal B r t
    HasDerivAt (fun v=>launchNormal B r v u) (-normalForceVariation γ Z u+
      (B r).frameTangential t u*arcDerivative γ Z u) t := by
  let C:=materialLaunchSlice B oi smooth ht pos period
  let γ:=(B r).position t
  let N:=normal γ u
  let T:=tangent γ u
  let Z:=launchNormal B r t
  let A:=C.frameTangential r u
  let Λ:=(B r).frameTangential t u
  let Fs:=arcDerivative γ (force γ) u
  let k:=curvature γ u
  let Zs:=arcDerivative γ Z u
  let dF:=normalForceVariation γ Z u
  let Γ:=fun a v=>(B a).position v u
  have hΓ : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>Γ z.1 z.2) (I×ˢJ) :=
    smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun z hz=>⟨hz.1,hz.2,mem_univ u⟩)
  obtain ⟨V,mixed,ph⟩:=common_mixed_velocity oi (B r).time_open hΓ hr ht
  have dtw : HasDerivAt (fun v=>launchField B r v u) V t:=mixed
  have dph : HasDerivAt (fun a=>(B a).velocity t u) V r:=ph
  have cg : C.velocityGradientNormal r u=Zs+k*A:=(C.velocityGradient_components hr u).2
  have cpos : C.position r=γ:=rfl
  have nr : HasDerivAt (fun a=>normal (C.position a) u) ((-(Zs+k*A)) • T) r := by
    rw [←cg]
    simpa only [T,cpos,Complex.real_smul,Complex.ofReal_neg] using C.normal_time_hasDerivAt hr u
  have nt : HasDerivAt (fun v=>normal ((B r).position v) u) ((Fs-k*Λ) • T) t:=
    (B r).physical_normal_rotation (flow r hr) ht u
  have fixed : HasDerivAt (fun a=>force (C.position a) u) (dF+A*Fs) r:=C.material_force_hasDerivAt hr u
  have trace : (fun a=>-force (C.position a) u) =ᶠ[𝓝 r] (fun a=>inner ℝ ((B a).velocity t u) (normal (C.position a) u)) := by
    filter_upwards [oi.mem_nhds hr] with a ha using ((flow a ha) t ht u).symm
  have eq:=((dph.inner ℝ nr).congr_of_eventuallyEq trace).unique fixed.neg
  change inner ℝ ((B r).velocity t u) ((-(Zs+k*A)) • T)+inner ℝ V N = -(dF+A*Fs) at eq
  rw [real_inner_smul_right] at eq
  change -(Zs+k*A)*Λ+inner ℝ V N=-(dF+A*Fs) at eq
  apply (dtw.inner ℝ nt).congr_deriv
  change inner ℝ (launchField B r t u) ((Fs-k*Λ) • T)+inner ℝ V N= -dF+Λ*Zs
  rw [real_inner_smul_right]
  change (Fs-k*Λ)*A+inner ℝ V N= -dF+Λ*Zs
  linarith only [eq]

end SmoothPeriodicImmersion
end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.launchNormal_gauged_hasDerivAt
