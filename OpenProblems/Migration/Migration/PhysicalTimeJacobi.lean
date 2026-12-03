import Migration.GeometricJacobiPairing

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

/-- On a rectangle in two distinct time parameters, differentiating the actual
first partial in physical time gives the launch derivative of the actual
physical velocity. -/
private theorem twoTime_mixed {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J)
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

/-- Joint smoothness of the two-parameter position, in launch parameter,
physical time and material label. -/
def SmoothLaunchFamily (I : Set ℝ) (B : ℝ→SmoothPeriodicImmersion J) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ×(ℝ×ℝ)=>(B z.1).position z.2.1 z.2.2) (I ×ˢ (J ×ˢ (univ : Set ℝ)))

def launchField (B : ℝ→SmoothPeriodicImmersion J) (r t u : ℝ) : ℂ :=
  deriv (fun a=>(B a).position t u) r

def launchNormal (B : ℝ→SmoothPeriodicImmersion J) (r t u : ℝ) : ℝ :=
  inner ℝ (launchField B r t u) (normal ((B r).position t) u)

theorem launchNormal_joint_smooth (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {r : ℝ} (hr : r∈I) :
    ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>launchNormal B r z.1 z.2) (J ×ˢ (univ : Set ℝ)) := by
  let Γ:=fun z : ℝ×(ℝ×ℝ)=>(B z.1).position z.2.1 z.2.2
  let Ω:=I ×ˢ (J ×ˢ (univ : Set ℝ))
  have op : IsOpen Ω:=oi.prod ((B r).time_open.prod isOpen_univ)
  have joint : ContDiffOn ℝ ∞ Γ Ω:=smooth
  let V:=fun z=>fderiv ℝ Γ z ((1:ℝ),(0:ℝ×ℝ))
  have dv : ContDiffOn ℝ ∞ V Ω:=(joint.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
  have s : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>V (r,z)) (J×ˢ(univ:Set ℝ)) :=
    dv.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz=>⟨hr,hz⟩)
  have eq (z : ℝ×ℝ) (hz : z∈J×ˢ(univ:Set ℝ)) : launchField B r z.1 z.2=V (r,z) := by
    have p : (r,z)∈Ω:=⟨hr,hz⟩
    have d:=(joint.differentiableOn (by simp) (r,z) p).differentiableAt (op.mem_nhds p)
    exact (d.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))).deriv
  exact (s.congr eq).inner ℝ (B r).normal_joint_smooth

/-- At a fixed physical observation time, the launch family may be normally
registered on just that time slice. Each individual launched solution uses
its material normal-flow gauge in physical time nearby. -/
theorem launchNormal_physical_hasDerivAt (C : SmoothPeriodicImmersion I)
    (B : ℝ→SmoothPeriodicImmersion J) {Z : ℝ→ℝ→ℝ} (path : C.IsNormalPath Z)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).IsNormalFEF)
    {r t : ℝ} (hr : r∈I) (ht : t∈J)
    (registered : ∀a∈I,C.position a=(B a).position t) (u : ℝ) :
    HasDerivAt (fun v=>launchNormal B r v u) (-normalForceVariation (C.position r) (Z r) u) t := by
  let Γ:=fun a v=>(B a).position v u
  have hΓ : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ=>Γ z.1 z.2) (I×ˢJ) :=
    smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun z hz=>⟨hz.1,hz.2,mem_univ u⟩)
  have mixed:=twoTime_mixed C.time_open (B r).time_open hΓ hr ht
  let γ:=C.position r
  let N:=normal γ u
  let T:=tangent γ u
  let dF:=normalForceVariation γ (Z r) u
  let da:=-(C.velocityGradientNormal r u)
  let dt:=-((B r).velocityGradientNormal t u)
  have rn : HasDerivAt (fun a=>normal (C.position a) u) (da • T) r := by
    simpa only [da,γ,T,Complex.real_smul,Complex.ofReal_neg] using C.normal_time_hasDerivAt hr u
  have tn : HasDerivAt (fun v=>normal ((B r).position v) u) (dt • T) t := by
    simpa only [Complex.real_smul,Complex.ofReal_neg,γ,T,dt,registered r hr]
      using (B r).normal_time_hasDerivAt ht u
  have dF0:=C.normalPath_force_hasDerivAt path hr u
  have var:=dF0.neg.smul rn
  let V:=(-force γ u) • da • T+(-dF) • N
  have dphys : HasDerivAt (fun a=>deriv (Γ a) t) V r := by
    apply var.congr_of_eventuallyEq
    filter_upwards [C.time_open.mem_nhds hr] with a ha
    change (B a).velocity t u= -force (C.position a) u • normal (C.position a) u
    rw [registered a ha,(B a).velocity_eq_normal (flow a ha) ht u]
  rw [dphys.deriv] at mixed
  have jac : HasDerivAt (fun v=>launchField B r v u) V t:=mixed
  have coincidence : (fun a=>(B a).position t u) =ᶠ[𝓝 r] (fun a=>C.position a u) := by
    filter_upwards [C.time_open.mem_nhds hr] with a ha using congrFun (registered a ha).symm u
  have init : launchField B r t u=Z r u • N :=
    coincidence.deriv_eq.trans (path r hr u).deriv
  apply (jac.inner ℝ tn).congr_deriv
  rw [add_comm]
  change inner ℝ V (normal ((B r).position t) u)+inner ℝ (launchField B r t u) (dt • T) = -dF
  rw [←registered r hr,init]
  have TN : inner ℝ T N=0:=tangent_normal_orthogonal (γ:=γ) u
  have NT : inner ℝ N T=0:=by rw [real_inner_comm,TN]
  have NN : inner ℝ N N=1:=by
    change inner ℝ (normal γ u) (normal γ u)=1
    rw [real_inner_self_eq_norm_sq,normal_unit (C.immersion r hr),one_pow]
  change inner ℝ V N+inner ℝ (Z r u • N) (dt • T) = -dF
  simp only [V,inner_add_left,real_inner_smul_left,real_inner_smul_right,TN,NT,NN,
    mul_zero,mul_one,zero_add,add_zero]

end SmoothPeriodicImmersion
end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.launchNormal_physical_hasDerivAt
