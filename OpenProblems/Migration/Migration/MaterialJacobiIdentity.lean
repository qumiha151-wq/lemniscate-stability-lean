import Migration.MaterialForceVariation

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

/-- On a rectangle in two distinct time parameters, differentiating the actual
first partial in physical time gives the launch derivative of the actual
physical velocity. -/
private theorem material_time_mixed {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J)
    {f : ℝ→ℝ→ℂ} (smooth : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>f z.1 z.2) (I ×ˢ J))
    {r t : ℝ} (hr : r∈I) (ht : t∈J) :
    HasDerivAt (fun v=>deriv (fun a=>f a v) r) (deriv (fun a=>deriv (f a) t) r) t := by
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
  rw [eq₂.deriv_eq,deriv_time_eq_partialTime s₂,actual_partials_commute
    ((smooth (r,t) pair).contDiffAt (op.mem_nhds pair) |>.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
  exact (s₁.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))).congr_of_eventuallyEq eq₁

namespace SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- The actual material family obtained by fixing a physical observation time
and varying the launch parameter. Its true launch velocity need not be normal. -/
def materialLaunchSlice (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {t : ℝ} (ht : t∈J) {P : ℝ} (pos : 0<P)
    (period : ∀a∈I,Function.Periodic ((B a).position t) P) : SmoothPeriodicImmersion I where
  time_open:=oi
  period:=P
  period_pos:=pos
  position:=fun a=>(B a).position t
  joint_smooth:=smooth.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    (fun _ h=>⟨h.1,ht,h.2⟩)
  periodic:=period
  immersion:=fun a _=>(B a).immersion t ht

private theorem flow_normal_gradient (D : SmoothPeriodicImmersion J) (flow : D.IsNormalFEF)
    {t : ℝ} (ht : t∈J) (u : ℝ) :
    D.velocityGradientNormal t u= -arcDerivative (D.position t) (force (D.position t)) u := by
  let γ:=D.position t
  have Z : D.frameNormal t=fun x=>-force γ x := by
    funext x
    simp only [frameNormal,D.velocity_eq_normal flow ht x,real_inner_smul_left,
      real_inner_self_eq_norm_sq,normal_unit (D.immersion t ht),one_pow,mul_one,γ]
  have A : D.frameTangential t u=0 := by
    rw [frameTangential,D.velocity_eq_normal flow ht u,real_inner_smul_left,
      real_inner_comm,tangent_normal_orthogonal,mul_zero]
  have d:=(((force_smooth (D.position_slice_smooth ht) (D.immersion t ht)).differentiable
    (by simp) u).hasDerivAt.neg)
  change HasDerivAt (fun x=>-force γ x) _ u at d
  rw [(D.velocityGradient_components ht u).2,Z,A,mul_zero,add_zero,arcDerivative,d.deriv]
  change (speed γ u)⁻¹ * -deriv (force γ) u = -((speed γ u)⁻¹ * deriv (force γ) u)
  ring

/-- The normal projection of a genuine solution family in arbitrary launch
labels satisfies the homogeneous geometric Jacobi equation. The force
transport and normal-frame rotation cancel their tangential terms. -/
theorem launchNormal_material_hasDerivAt (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).IsNormalFEF)
    {r t : ℝ} (hr : r∈I) (ht : t∈J) {P : ℝ} (pos : 0<P)
    (period : ∀a∈I,Function.Periodic ((B a).position t) P) (u : ℝ) :
    HasDerivAt (fun v=>launchNormal B r v u)
      (-normalForceVariation ((B r).position t) (launchNormal B r t) u) t := by
  let C:=materialLaunchSlice B oi smooth ht pos period
  let γ:=(B r).position t
  let N:=normal γ u
  let T:=tangent γ u
  let Z:=launchNormal B r t
  let A:=C.frameTangential r u
  let F:=force γ u
  let Fs:=arcDerivative γ (force γ) u
  let dF:=normalForceVariation γ Z u
  let da:= -(C.velocityGradientNormal r u)
  let Γ:=fun a v=>(B a).position v u
  have hΓ : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>Γ z.1 z.2) (I×ˢJ) :=
    smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun z hz=>⟨hz.1,hz.2,mem_univ u⟩)
  have mixed:=material_time_mixed oi (B r).time_open hΓ hr ht
  have cpos : C.position r=γ:=rfl
  have rn : HasDerivAt (fun a=>normal (C.position a) u) (da • T) r := by
    simpa only [da,T,cpos,Complex.real_smul,Complex.ofReal_neg] using C.normal_time_hasDerivAt hr u
  have tn : HasDerivAt (fun v=>normal ((B r).position v) u) (Fs • T) t := by
    simpa only [Fs,T,γ,Complex.real_smul,(B r).flow_normal_gradient (flow r hr) ht u,
      Complex.ofReal_neg,neg_neg] using (B r).normal_time_hasDerivAt ht u
  have spatial : HasDerivAt (fun a=>force (C.position a) u) (dF+A*Fs) r:=
    C.material_force_hasDerivAt hr u
  let W:=(-F) • da • T+(-(dF+A*Fs)) • N
  have dphys : HasDerivAt (fun a=>deriv (Γ a) t) W r := by
    apply (spatial.neg.smul rn).congr_of_eventuallyEq
    filter_upwards [oi.mem_nhds hr] with a ha using (B a).velocity_eq_normal (flow a ha) ht u
  rw [dphys.deriv] at mixed
  have vari : HasDerivAt (fun v=>launchField B r v u) W t:=mixed
  apply (vari.inner ℝ tn).congr_deriv
  have TN : inner ℝ T N=0:=tangent_normal_orthogonal (γ:=γ) u
  have NN : inner ℝ N N=1:=by
    change inner ℝ (normal γ u) (normal γ u)=1
    rw [real_inner_self_eq_norm_sq,normal_unit ((B r).immersion t ht),one_pow]
  have tan : inner ℝ (launchField B r t u) T=A:=rfl
  change inner ℝ (launchField B r t u) (Fs • T)+inner ℝ W N= -dF
  simp only [W,inner_add_left,real_inner_smul_right,real_inner_smul_left,tan,TN,NN,
    mul_zero,mul_one,zero_add]
  ring

end SmoothPeriodicImmersion
end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.launchNormal_material_hasDerivAt

