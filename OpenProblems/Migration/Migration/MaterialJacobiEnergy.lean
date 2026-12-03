import Migration.MaterialJacobiIdentity
import Migration.MaterialJacobiPairing

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I J : Set ℝ}

def materialJacobiForm (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) :=
  let γ:=(B r).position t
  let z:=launchNormal B r t
  let S:=scalarArcJet γ z
  ∫u in (0:ℝ)..(B r).period,NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u)
    (z u) (S 1 u) (S 2 u)*speed γ u

/-- In arbitrary material labels on the launch family, the true norm of
its normal component has the same physical-time energy derivative. -/
theorem physicalLaunchEnergy_material_hasDerivAt (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) (flow : ∀a∈I,(B a).IsNormalFEF)
    {r t : ℝ} (hr : r∈I) (ht : t∈J)
    (period : ∀a∈I,Function.Periodic ((B a).position t) (B r).period) :
    HasDerivAt (physicalLaunchEnergy B r) (materialJacobiForm B r t) t := by
  let γ:=(B r).position t
  let z:=launchNormal B r t
  let D:=fun v u=>(launchNormal B r v u)^2/2*speed ((B r).position v) u
  let C:=materialLaunchSlice B oi smooth ht (B r).period_pos period
  let p:=(B r).materialSlice ht
  have cz : ContDiff ℝ ∞ z:=C.frameNormal_smooth hr
  have pz : Function.Periodic z (B r).period:=C.frameNormal_periodic hr
  have s:=launchNormal_joint_smooth B oi smooth hr
  have sd : ContDiffOn ℝ ∞ (fun q : ℝ×ℝ=>D q.1 q.2) (J×ˢ(univ:Set ℝ)) :=
    ((s.pow 2).div_const 2).mul (B r).speed_joint_smooth
  have hd:=hasDerivAt_intervalIntegral_of_jointC1 (F:=D) (a:=0) (b:=(B r).period)
    (B r).time_open (sd.of_le (by simp)) ht
  apply hd.congr_deriv
  have ibp:=p.material_jacobi_pairing cz pz
  change (∫u in (0:ℝ)..(B r).period,(-z u*normalForceVariation γ z u+
    1/2*curvature γ u*force γ u*z u^2)*speed γ u)=materialJacobiForm B r t at ibp
  rw [←ibp]
  apply intervalIntegral.integral_congr
  intro u _
  have dz:=launchNormal_material_hasDerivAt B oi smooth flow hr ht (B r).period_pos period u
  have ds:=(B r).speed_normal_hasDerivAt (flow r hr) ht u
  have q:=((dz.pow 2).div_const 2).mul ds
  change HasDerivAt (fun v=>D v u) _ t at q
  dsimp only
  rw [q.deriv]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,γ,z]
  ring

/-- All geometric inputs needed at an interior time. Each individual
trajectory uses material normal flow in physical time. The actual launch
field is allowed any tangential component. -/
structure MaterialObservation (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) where
  launchDomain : Set ℝ
  timeDomain : Set ℝ
  launchOpen : IsOpen launchDomain
  timeOpen : IsOpen timeDomain
  timeSubset : timeDomain⊆J
  launchMem : r∈launchDomain
  timeMem : t∈timeDomain
  smooth : SmoothLaunchFamily launchDomain (fun a=>(B a).restrictJacobiTime timeOpen timeSubset)
  flow : ∀a∈launchDomain,((B a).restrictJacobiTime timeOpen timeSubset).IsNormalFEF
  periodic : ∀a∈launchDomain,Function.Periodic ((B a).position t) (B r).period

theorem MaterialObservation.hasDerivAt {B : ℝ→SmoothPeriodicImmersion J} {r t : ℝ}
    (o : MaterialObservation B r t) :
    HasDerivAt (physicalLaunchEnergy B r) (materialJacobiForm B r t) t :=
  physicalLaunchEnergy_material_hasDerivAt (fun a=>(B a).restrictJacobiTime o.timeOpen o.timeSubset)
    o.launchOpen o.smooth o.flow o.launchMem o.timeMem o.periodic

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalLaunchEnergy_material_hasDerivAt
