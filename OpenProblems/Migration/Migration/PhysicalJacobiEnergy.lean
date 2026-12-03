import Migration.PhysicalTimeJacobi

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- The true half squared arclength norm of the normal component of a launch
variation, at fixed launch parameter and variable physical time. -/
def physicalLaunchEnergy (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) : ℝ :=
  ∫u in (0:ℝ)..(B r).period,(launchNormal B r t u)^2/2*speed ((B r).position t) u

theorem launchNormal_registered (C : SmoothPeriodicImmersion I) (B : ℝ→SmoothPeriodicImmersion J)
    {Z : ℝ→ℝ→ℝ} (path : C.IsNormalPath Z) {r t : ℝ} (hr : r∈I)
    (registered : ∀a∈I,C.position a=(B a).position t) (u : ℝ) :
    launchNormal B r t u=Z r u := by
  have eq : (fun a=>(B a).position t u) =ᶠ[𝓝 r] (fun a=>C.position a u) := by
    filter_upwards [C.time_open.mem_nhds hr] with a ha using congrFun (registered a ha).symm u
  change inner ℝ (deriv (fun a=>(B a).position t u) r) (normal ((B r).position t) u)=Z r u
  rw [eq.deriv_eq,(path r hr u).deriv,←registered r hr,real_inner_smul_left,
    real_inner_self_eq_norm_sq,normal_unit (C.immersion r hr),one_pow,mul_one]

/-- At a normally registered observation slice, differentiating the actual
physical-time energy gives the reduced arclength form. -/
theorem physicalLaunchEnergy_hasDerivAt (C : SmoothPeriodicImmersion I)
    (B : ℝ→SmoothPeriodicImmersion J) {Z : ℝ→ℝ→ℝ} (path : C.IsNormalPath Z)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).IsNormalFEF)
    {r t : ℝ} (hr : r∈I) (ht : t∈J)
    (registered : ∀a∈I,C.position a=(B a).position t)
    (period : (B r).period=C.period) :
    let γ:=C.position r
    let z:=Z r
    let S:=scalarArcJet γ z
    HasDerivAt (physicalLaunchEnergy B r) (∫u in (0:ℝ)..C.period,
      NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u) (z u)
        (S 1 u) (S 2 u)*speed γ u) t := by
  let D:=fun v u=>(launchNormal B r v u)^2/2*speed ((B r).position v) u
  have s:=launchNormal_joint_smooth B C.time_open smooth hr
  have sd : ContDiffOn ℝ ∞ (fun q : ℝ×ℝ=>D q.1 q.2) (J×ˢ(univ:Set ℝ)) :=
    ((s.pow 2).div_const 2).mul (B r).speed_joint_smooth
  have hd:=hasDerivAt_intervalIntegral_of_jointC1 (F:=D) (a:=0) (b:=(B r).period)
    (B r).time_open (sd.of_le (by simp)) ht
  apply hd.congr_deriv
  rw [period,←C.normalPath_integrated_reducedForm path hr]
  apply intervalIntegral.integral_congr
  intro u _
  have dz:=C.launchNormal_physical_hasDerivAt B path smooth flow hr ht registered u
  have ds:=(B r).speed_normal_hasDerivAt (flow r hr) ht u
  have q:=((dz.pow 2).div_const 2).mul ds
  change HasDerivAt (fun v=>D v u) _ t at q
  dsimp only
  rw [q.deriv,(C.normalPath_force_hasDerivAt path hr u).deriv]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    C.launchNormal_registered B path hr registered u,←registered r hr]
  ring

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalLaunchEnergy_hasDerivAt
