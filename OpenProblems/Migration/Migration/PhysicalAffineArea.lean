import Migration.AffineAreaSquare
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

namespace MigrationGeometry.Flow.SmoothPeriodicImmersion

variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

/-- A companion coordinate representing a quarter-turn before height projection. -/
def areaCompanion (H : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  H.comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)

theorem areaCompanion_apply (H : ℂ →L[ℝ] ℝ) (v : ℂ) :
    areaCompanion H v = H (Complex.I*v) := rfl

/-- Green boundary representation of the area moment of the square of a shifted
unit projected coordinate. For a positively oriented Jordan boundary this is the
ordinary moment of its enclosed region. -/
def affineAreaMoment (H : ℂ →L[ℝ] ℝ) (a t : ℝ) : ℝ :=
  ∫ u in 0..c.period, -((H (c.position t u)+a)^3/3) *
      areaCompanion H (deriv (c.position t) u)

theorem affineAreaMoment_hasDerivAt (hf : c.IsNormalFEF) (e : ℂ) (he : ‖e‖=1)
    (a : ℝ) {t : ℝ} (ht : t ∈ I) :
    let H := innerSL ℝ e
    let x := c.position t
    HasDerivAt (c.affineAreaMoment H a)
      (∫ u in 0..c.period, curvature x u/2 *
        (curvature x u*(H (x u)+a)+2*H (normal x u))^2 * speed x u) t := by
  let H := innerSL ℝ e
  let K := areaCompanion H
  let h := fun v u => H (c.position v u)+a
  let p := fun v u => h v u^3/3
  let R := fun v u => -(h v u)^2*H (c.velocity v u)*K (deriv (c.position v) u) -
      p v u*K (deriv (c.velocity v) u)
  let x := c.position t
  let V := c.velocity t
  have hsub : I ×ˢ uIcc 0 c.period ⊆ I ×ˢ (univ : Set ℝ) := fun _ hz=>⟨hz.1,mem_univ _⟩
  have ch := (H.continuous.comp_continuousOn c.joint_smooth.continuousOn).add
    (continuousOn_const (c:=a))
  have chv := H.continuous.comp_continuousOn c.velocity_joint_smooth.continuousOn
  have cxu := K.continuous.comp_continuousOn
    (joint_smooth_deriv_space c.time_open c.joint_smooth).continuousOn
  have cvu := K.continuous.comp_continuousOn
    (joint_smooth_deriv_space c.time_open c.velocity_joint_smooth).continuousOn
  have raw : HasDerivAt (c.affineAreaMoment H a) (∫ u in 0..c.period,R t u) t := by
    apply hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=c.period)
      (F:=fun v u=> -p v u*K (deriv (c.position v) u)) (D:=R) c.time_open
    · exact (((ch.pow 3).div_const 3).neg.mul cxu).mono hsub
    · exact (((((ch.pow 2).neg.mul chv).mul cxu).sub (((ch.pow 3).div_const 3).mul cvu))).mono hsub
    · intro v hv u _
      have dh : HasDerivAt (fun r=>h r u) (H (c.velocity v u)) v :=
        (H.hasFDerivAt.comp_hasDerivAt v (c.position_time_hasDerivAt hv u)).add_const a
      have dx := K.hasFDerivAt.comp_hasDerivAt v (c.position_space_time_hasDerivAt hv u)
      apply ((((dh.pow 3).div_const 3).neg).mul dx).congr_deriv
      dsimp only [R,p,Pi.neg_apply,Pi.div_apply,Pi.pow_apply,Function.comp_apply]
      ring
    · exact ht
  have sm := c.position_slice_smooth ht
  have reg := c.immersion t ht
  have ps := c.periodic t ht
  have vsm := c.velocity_slice_smooth ht
  have vp : Function.Periodic V c.period := by
    intro u
    rw [show V (u+c.period)= -(force x (u+c.period)) • normal x (u+c.period) from
      c.velocity_eq_normal hf ht _,show V u= -(force x u) • normal x u from c.velocity_eq_normal hf ht _,
      force_periodic sm reg ps u,normal_periodic sm ps u]
  let F := fun u=>h t u^2*force x u*speed x u
  let Q := fun u=>p t u*K (V u)
  have hh : Continuous (h t) := (H.continuous.comp sm.continuous).add continuous_const
  have hj : Continuous F := ((hh.pow 2).mul (force_smooth sm reg).continuous).mul (speed_smooth sm reg).continuous
  have hr : Continuous (R t) := by
    exact ((((hh.pow 2).neg.mul (H.continuous.comp vsm.continuous)).mul
      (K.continuous.comp ((contDiff_infty_iff_deriv.mp sm).2.continuous))).sub
      (((hh.pow 3).div_const 3).mul (K.continuous.comp ((contDiff_infty_iff_deriv.mp vsm).2.continuous))))
  have boundary (u : ℝ) : HasDerivAt Q (F u-R t u) u := by
    have dh : HasDerivAt (h t) (H (deriv x u)) u :=
      (H.hasFDerivAt.comp_hasDerivAt u (sm.differentiable (by simp) u).hasDerivAt).add_const a
    have dv := K.hasFDerivAt.comp_hasDerivAt u (vsm.differentiable (by simp) u).hasDerivAt
    apply (((dh.pow 3).div_const 3).mul dv).congr_deriv
    have Xder := (position_hasDerivAt sm reg u).deriv
    have Vder : V u= -(force x u) • normal x u := c.velocity_eq_normal hf ht u
    have kt : K (tangent x u)=H (normal x u) := rfl
    have kn : K (normal x u)= -H (tangent x u) := by
      change H (Complex.I*(Complex.I*tangent x u))=_
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul,map_neg]
    have unit := unit_projection_identity he (tangent x u)
    change H (tangent x u)^2+H (normal x u)^2=_ at unit
    rw [tangent_unit reg u,one_pow] at unit
    have hx₁ : H (deriv x u)=speed x u*H (tangent x u) := by
      rw [show deriv x u=speed x u • tangent x u from Xder,map_smul,smul_eq_mul]
    have hx₂ : K (deriv x u)=speed x u*H (normal x u) := by
      rw [show deriv x u=speed x u • tangent x u from Xder,map_smul,smul_eq_mul,kt]
    have hv₁ : H (V u)= -force x u*H (normal x u) := by rw [Vder,map_smul,smul_eq_mul]
    have hv₂ : K (V u)=force x u*H (tangent x u) := by rw [Vder,map_smul,smul_eq_mul,kn];ring
    change (3*(h t u)^2*H (deriv x u)/3)*K (V u)+(h t u)^3/3*K (deriv V u) =
      h t u^2*force x u*speed x u -
      (-(h t u)^2*H (V u)*K (deriv x u) - h t u^3/3*K (deriv V u))
    rw [hx₁,hx₂,hv₁,hv₂]
    linear_combination (h t u)^2*force x u*speed x u*unit
  have qb : Q c.period=Q 0 := by
    change ((H (x c.period)+a)^3/3)*K (V c.period)=((H (x 0)+a)^3/3)*K (V 0)
    rw [show x c.period=x 0 by simpa using ps 0,show V c.period=V 0 by simpa using vp 0]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun u _=>boundary u) ((hj.sub hr).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (hj.intervalIntegrable ..) (hr.intervalIntegrable ..),qb,sub_self] at ft
  apply raw.congr_deriv
  change _ = ∫ u in (0:ℝ)..c.period, curvature x u/2 *
    (curvature x u*(H (x u)+a)+2*H (normal x u))^2*speed x u
  rw [← affine_square_flux sm reg ps H a]
  change _=∫u in (0:ℝ)..c.period,F u
  linarith

theorem affineAreaMoment_mono (hf : c.IsNormalFEF) (e : ℂ) (he : ‖e‖=1)
    (a : ℝ) {s t : ℝ} (hst : s≤t) (slab : Icc s t⊆I)
    (convexity : ∀ v ∈ Icc s t, ∀ u, 0≤curvature (c.position v) u) :
    c.affineAreaMoment (innerSL ℝ e) a s ≤ c.affineAreaMoment (innerSL ℝ e) a t := by
  let f := c.affineAreaMoment (innerSL ℝ e) a
  have der (v : ℝ) (hv : v∈Icc s t) := c.affineAreaMoment_hasDerivAt hf e he a (slab hv)
  apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun v hv=>(der v hv).continuousAt.continuousWithinAt)
    (fun v hv=>(der v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (fun v hv=>?_ ) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have vm : v∈Icc s t := interior_subset hv
  rw [(der v vm).deriv]
  apply intervalIntegral.integral_nonneg c.period_pos.le
  intro u _
  exact mul_nonneg (mul_nonneg (by linarith [convexity v vm u]) (sq_nonneg _)) (norm_nonneg _)

end MigrationGeometry.Flow.SmoothPeriodicImmersion

