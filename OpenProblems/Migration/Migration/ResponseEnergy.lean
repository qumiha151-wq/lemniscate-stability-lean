import Migration.GaugedMaterialJacobi

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem drop_flux {D E G : ℝ → ℝ} {P : ℝ} (cd : Continuous D)
    (sg : ContDiff ℝ ∞ G) (pg : Function.Periodic G P)
    (id : ∀ u, D u - deriv G u = E u) :
    (∫ u in (0:ℝ)..P, D u) = ∫ u in (0:ℝ)..P, E u := by
  have hi : IntervalIntegrable (deriv G) volume 0 P :=
    (contDiff_infty_iff_deriv.mp sg).2.continuous.intervalIntegrable 0 P
  have z : (∫ u in (0:ℝ)..P, deriv G u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (sg.differentiable (by simp) u).hasDerivAt) hi]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  calc
    _ = ∫ u in (0:ℝ)..P, D u - deriv G u := by
      rw [intervalIntegral.integral_sub (cd.intervalIntegrable ..) hi,z,sub_zero]
    _ = _ := intervalIntegral.integral_congr (fun u _ => id u)

variable {I J : Set ℝ}

/-- Tangential transport of the normal variation and the change of arclength
density contribute exactly the derivative of a periodic flux. -/
theorem physicalLaunchEnergy_gauged_hasDerivAt (B : ℝ → SmoothPeriodicImmersion J)
    (oi : IsOpen I) (smooth : SmoothLaunchFamily I B)
    (flow : ∀ a ∈ I, (B a).HasElasticNormalVelocity) {r t : ℝ} (hr : r ∈ I) (ht : t ∈ J)
    (period : ∀ a ∈ I, Function.Periodic ((B a).position t) (B r).period) :
    HasDerivAt (physicalLaunchEnergy B r) (materialJacobiForm B r t) t := by
  let γ := (B r).position t
  let z := launchNormal B r t
  let A := (B r).frameTangential t
  let D := fun v u => (launchNormal B r v u)^2/2 * speed ((B r).position v) u
  let G := fun u => A u * (z u ^ 2 / 2)
  let C := materialLaunchSlice B oi smooth ht (B r).period_pos period
  let p := (B r).materialSlice ht
  have cz : ContDiff ℝ ∞ z := C.frameNormal_smooth hr
  have pz : Function.Periodic z (B r).period := C.frameNormal_periodic hr
  have ca : ContDiff ℝ ∞ A := (B r).frameTangential_smooth ht
  have pa : Function.Periodic A (B r).period := by
    intro u
    simp only [A,frameTangential,(B r).velocity_periodic ht u,
      tangent_periodic ((B r).position_slice_smooth ht) ((B r).periodic t ht) u]
  have cg : ContDiff ℝ ∞ G := ca.mul ((cz.pow 2).div_const 2)
  have pg : Function.Periodic G (B r).period := fun u => by simp only [G,pa u,pz u]
  have s := launchNormal_joint_smooth B oi smooth hr
  have sd : ContDiffOn ℝ ∞ (fun q : ℝ×ℝ => D q.1 q.2) (J ×ˢ (univ : Set ℝ)) :=
    ((s.pow 2).div_const 2).mul (B r).speed_joint_smooth
  have cd : Continuous (fun u => deriv (fun v => D v u) t) :=
    (joint_smooth_space_slice (f:=fun v u => deriv (fun w => D w u) v)
      (joint_smooth_deriv_time (f:=D) (B r).time_open sd) ht).continuous
  have hd := hasDerivAt_intervalIntegral_of_jointC1 (F:=D) (a:=0) (b:=(B r).period)
    (B r).time_open (sd.of_le (by simp)) ht
  apply hd.congr_deriv
  have ibp := p.material_jacobi_pairing cz pz
  change (∫ u in (0:ℝ)..(B r).period,(-z u*normalForceVariation γ z u+
    1/2*curvature γ u*force γ u*z u^2)*speed γ u)=materialJacobiForm B r t at ibp
  rw [←ibp]
  apply drop_flux cd cg pg
  intro u
  have dz := launchNormal_gauged_hasDerivAt B oi smooth flow hr ht (B r).period_pos period u
  have ds := (B r).speed_time_hasDerivAt ht u
  rw [((B r).velocityGradient_components ht u).1,flow r hr t ht u] at ds
  have q := ((dz.pow 2).div_const 2).mul ds
  change HasDerivAt (fun v => D v u) _ t at q
  have da : HasDerivAt A (speed γ u * arcDerivative γ A u) u :=
    hasDerivAt_speed_smul_arcDerivative ((B r).immersion t ht) (ca.differentiable (by simp)) u
  have du : HasDerivAt z (speed γ u * arcDerivative γ z u) u :=
    hasDerivAt_speed_smul_arcDerivative ((B r).immersion t ht) (cz.differentiable (by simp)) u
  have g := da.mul ((du.pow 2).div_const 2)
  change HasDerivAt G _ u at g
  rw [q.deriv,g.deriv]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,γ,z,A]
  ring

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalLaunchEnergy_gauged_hasDerivAt
