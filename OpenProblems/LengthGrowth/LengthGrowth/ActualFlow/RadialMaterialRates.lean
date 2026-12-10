import LengthGrowth.ActualFlow.RadialMaterialRelabel
import LengthGrowth.ActualFlow.MixedPartials
import LengthGrowth.ActualFlow.ArclengthIntegrals

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Material.LabelMap
open LengthGrowth.ActualFlow
variable {J:Set ℝ} {D:SmoothPeriodicImmersion J} (Q:LabelMap D)

theorem velocity_eq {t:ℝ} (ht:t∈J) (x:ℝ) :
    Q.reparam.velocity t x=D.velocity t (Q.q t x)+
      deriv (fun r=>Q.q r x) t • deriv (D.position t) (Q.q t x) := by
  let g:=fun z:ℝ×ℝ=>D.position z.1 z.2
  let u:=Q.q t x
  let b:=deriv (fun r=>Q.q r x) t
  have ho:=D.time_open.prod (isOpen_univ : IsOpen (univ:Set ℝ))
  have dg:DifferentiableAt ℝ g (t,u) :=
    (D.joint_smooth.differentiableOn (by simp) (t,u) ⟨ht,mem_univ _⟩).differentiableAt
      (ho.mem_nhds ⟨ht,mem_univ _⟩)
  have dq:HasDerivAt (fun r=>Q.q r x) b t:=joint_smooth_time_hasDerivAt D.time_open Q.smooth ht x
  have dp:HasDerivAt (fun r:ℝ=>(r,Q.q r x)) (1,b) t:=(hasDerivAt_id t).prodMk dq
  change deriv (g ∘ (fun r:ℝ=>(r,Q.q r x))) t=_
  rw [(dg.hasFDerivAt.comp_hasDerivAt t dp).deriv]
  have split:((1,b):ℝ×ℝ)=(1,0)+b • (0,1):=by ext <;> simp
  rw [split,map_add,map_smul]
  have a:=deriv_time_eq_partialTime dg
  have c:=deriv_space_eq_partialSpace dg
  change D.velocity t u=fderiv ℝ g (t,u) (1,0) at a
  change deriv (D.position t) u=fderiv ℝ g (t,u) (0,1) at c
  rw [←a,←c]

theorem normal_velocity_eq {t:ℝ} (ht:t∈J) (x:ℝ) :
    inner ℝ (Q.reparam.velocity t x) (normal (Q.reparam.position t) x) =
      inner ℝ (D.velocity t (Q.q t x)) (normal (D.position t) (Q.q t x)) := by
  let γ:=D.position t
  let u:=Q.q t x
  have g : deriv γ u=speed γ u • tangent γ u :=
    (position_hasDerivAt (D.position_slice_smooth ht) (D.immersion t ht) u).deriv
  have n : normal (Q.reparam.position t) x=normal γ u :=
    congrArg (Complex.I*·) (congrFun (Q.tangent_eq ht) x)
  rw [Q.velocity_eq ht x,n]
  change inner ℝ (D.velocity t u+deriv (fun r=>Q.q r x) t • deriv γ u) (normal γ u)=_
  rw [g,inner_add_left,real_inner_smul_left,real_inner_smul_left,tangent_normal_orthogonal,mul_zero,mul_zero,add_zero]

theorem elastic {t : ℝ} (ht : t∈J)
    (flow : ∀u,inner ℝ (D.velocity t u) (normal (D.position t) u) = -force (D.position t) u) (x:ℝ) :
    inner ℝ (Q.reparam.velocity t x) (normal (Q.reparam.position t) x) = -force (Q.reparam.position t) x := by
  rw [Q.normal_velocity_eq ht x,flow,Q.force_eq ht]
  rfl

theorem length_eq {t : ℝ} (ht : t∈J) :
    materialLength (Q.reparam.position t) Q.period=materialLength (D.position t) D.period := by
  let q := Q.q t
  let γ := D.position t
  have hq : ContDiff ℝ ∞ q := joint_smooth_space_slice Q.smooth ht
  have cg : Continuous (speed γ) := (speed_smooth (D.position_slice_smooth ht) (D.immersion t ht)).continuous
  have sub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Q.period) (f:=q) (f':=deriv q) (g:=speed γ)
    (fun x _=>(hq.differentiable (by simp) x).hasDerivAt) (contDiff_infty_iff_deriv.mp hq).2.continuous.continuousOn cg
  have rate x : speed (Q.reparam.position t) x=speed γ (q x)*deriv q x := by
    rw [mul_comm]
    exact relabel_speed ((D.position_slice_smooth ht).differentiable (by simp)) (hq.differentiable (by simp)) (Q.positive t ht) x
  have period : q Q.period=q 0+D.period := by simpa only [zero_add] using Q.degreeOne t ht 0
  have shift := (speed_periodic (D.position_slice_smooth ht) (D.periodic t ht)).intervalIntegral_add_eq (q 0) 0
  unfold materialLength
  simp_rw [rate]
  simp only [Function.comp_apply] at sub
  rw [sub,period]
  simpa only [zero_add] using shift

end LengthGrowth.RadialWiener.Material.LabelMap
#print axioms LengthGrowth.RadialWiener.Material.LabelMap.elastic
#print axioms LengthGrowth.RadialWiener.Material.LabelMap.length_eq

