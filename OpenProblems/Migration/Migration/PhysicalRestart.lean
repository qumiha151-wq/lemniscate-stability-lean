import Migration.PhysicalJacobiEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {I J : Set ℝ}

/-- Differentiate the position of the launched solution at a moving physical
time and a moving material label. All three derivatives are those of one
jointly smooth position. -/
theorem launch_diagonal_hasDerivAt (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {r : ℝ} (hr : r∈I)
    {θ φ : ℝ→ℝ} {v w : ℝ} (dθ : HasDerivAt θ v r) (dφ : HasDerivAt φ w r)
    (ht : θ r∈J) :
    HasDerivAt (fun a=>(B a).position (θ a) (φ a))
      (launchField B r (θ r) (φ r)+v • (B r).velocity (θ r) (φ r)+
       w • deriv ((B r).position (θ r)) (φ r)) r := by
  let t:=θ r
  let u:=φ r
  let Γ:=fun z : ℝ×(ℝ×ℝ)=>(B z.1).position z.2.1 z.2.2
  let z:=(r,(t,u))
  let L:=fderiv ℝ Γ z
  have p : z∈I×ˢ(J×ˢ(univ:Set ℝ)):=⟨hr,ht,mem_univ _⟩
  have op : IsOpen (I ×ˢ (J ×ˢ (univ:Set ℝ))):=oi.prod ((B r).time_open.prod isOpen_univ)
  have df : DifferentiableAt ℝ Γ z :=
    (smooth.differentiableOn (by simp) z p).differentiableAt (op.mem_nhds p)
  have dd : HasFDerivAt Γ L (r,(t,u)):=df.hasFDerivAt
  have a : launchField B r t u=L (1,(0,0)) := by
    have p:=dd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (t,u)))
    exact p.deriv
  have b : (B r).velocity t u=L (0,(1,0)) := by
    have p:=dd.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)))
    exact p.deriv
  have c : deriv ((B r).position t) u=L (0,(0,1)) := by
    have p:=dd.comp_hasDerivAt u ((hasDerivAt_const u r).prodMk
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id u)))
    exact p.deriv
  have q : ((1:ℝ),(v,w))=((1:ℝ),((0:ℝ),(0:ℝ)))+v • (0,(1,0))+w • (0,(0,1)) := by
    ext <;> simp
  apply (dd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (dθ.prodMk dφ))).congr_deriv
  change L (1,(v,w))=launchField B r t u+v • (B r).velocity t u+w • deriv ((B r).position t) u
  rw [a,b,c,q,map_add,map_add,map_smul,map_smul]

/-- Normal launch velocity from the derivative of a prescribed restart
trace. The moving observation clock contributes its derivative times the
elastic force. The derivative of the material label cancels. -/
theorem launchNormal_restart (B : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {r : ℝ} (hr : r∈I)
    {θ φ : ℝ→ℝ} {v w : ℝ} (dθ : HasDerivAt θ v r) (dφ : HasDerivAt φ w r)
    (ht : θ r∈J)
    (rightVelocity : HasDerivWithinAt (fun t=>(B r).position t (φ r))
      ((-force ((B r).position (θ r)) (φ r)) • normal ((B r).position (θ r)) (φ r))
      (Ici (θ r)) (θ r)) {R : ℝ→ℂ} {V : ℂ}
    (trace : R =ᶠ[𝓝 r] fun a=>(B a).position (θ a) (φ a)) (rate : HasDerivAt R V r) :
    launchNormal B r (θ r) (φ r)=inner ℝ V (normal ((B r).position (θ r)) (φ r))+
      v*force ((B r).position (θ r)) (φ r) := by
  have d:=(launch_diagonal_hasDerivAt B oi smooth hr dθ dφ ht).congr_of_eventuallyEq trace
  have eq:=d.unique rate
  have vel:=(((B r).position_time_hasDerivAt ht (φ r)).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici (θ r))).symm.trans (rightVelocity.derivWithin (uniqueDiffWithinAt_Ici (θ r)))
  rw [←eq,vel,
    (position_hasDerivAt ((B r).position_slice_smooth ht) ((B r).immersion (θ r) ht) (φ r)).deriv]
  simp only [launchNormal,inner_add_left,real_inner_smul_left,tangent_normal_orthogonal,
    real_inner_self_eq_norm_sq,normal_unit ((B r).immersion (θ r) ht),one_pow,mul_one,mul_zero,
    add_zero]
  ring

/-- The launch derivative's normal component is invariant under a material
relabeling, which is fixed in physical time and equals the identity on the
chosen central trajectory. -/
theorem launchNormal_relabel (B D : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {r : ℝ} (hr : r∈I)
    {φ : ℝ→ℝ→ℝ} (central : φ r=id)
    (diff : ∀u,DifferentiableAt ℝ (fun a=>φ a u) r)
    (labels : ∀a∈I,∀v∈J,∀u,(D a).position v u=(B a).position v (φ a u))
    {v : ℝ} (hv : v∈J) (u : ℝ) :
    launchNormal D r v u=launchNormal B r v u := by
  have equal : (D r).position v=(B r).position v := by
    funext x
    simpa only [central,id_eq] using labels r hr v hv x
  have trace : (fun a=>(D a).position v u) =ᶠ[𝓝 r] (fun a=>(B a).position v (φ a u)) := by
    filter_upwards [oi.mem_nhds hr] with a ha using labels a ha v hv u
  have d:=(launch_diagonal_hasDerivAt B oi smooth hr (hasDerivAt_const r v)
    (diff u).hasDerivAt hv).congr_of_eventuallyEq trace
  change inner ℝ (deriv (fun a=>(D a).position v u) r) (normal ((D r).position v) u)=
    inner ℝ (launchField B r v u) (normal ((B r).position v) u)
  rw [d.deriv,equal]
  simp only [zero_smul,add_zero,central,id_eq,
    (position_hasDerivAt ((B r).position_slice_smooth hv) ((B r).immersion v hv) u).deriv,
    inner_add_left,real_inner_smul_left,tangent_normal_orthogonal,mul_zero,add_zero]

theorem physicalLaunchEnergy_relabel (B D : ℝ→SmoothPeriodicImmersion J) (oi : IsOpen I)
    (smooth : SmoothLaunchFamily I B) {r : ℝ} (hr : r∈I)
    {φ : ℝ→ℝ→ℝ} (central : φ r=id)
    (diff : ∀u,DifferentiableAt ℝ (fun a=>φ a u) r)
    (labels : ∀a∈I,∀v∈J,∀u,(D a).position v u=(B a).position v (φ a u))
    (period : (D r).period=(B r).period) {v : ℝ} (hv : v∈J) :
    physicalLaunchEnergy D r v=physicalLaunchEnergy B r v := by
  have equal : (D r).position v=(B r).position v := by
    funext x
    simpa only [central,id_eq] using labels r hr v hv x
  unfold physicalLaunchEnergy
  rw [period,equal]
  exact intervalIntegral.integral_congr fun u _=>by
    rw [launchNormal_relabel B D oi smooth hr central diff labels hv u]

/-- The reduced form controls the derivative of the original energy even
when a separate, physically frozen relabeling is chosen at each observation. -/
theorem physicalLaunchEnergy_relabel_hasDerivAt (C : SmoothPeriodicImmersion I)
    (B D : ℝ→SmoothPeriodicImmersion J) {Z : ℝ→ℝ→ℝ} (path : C.IsNormalPath Z)
    (sb : SmoothLaunchFamily I B) (sd : SmoothLaunchFamily I D) (flow : ∀a∈I,(D a).IsNormalFEF)
    {r t : ℝ} (hr : r∈I) (ht : t∈J) {φ : ℝ→ℝ→ℝ} (central : φ r=id)
    (diff : ∀u,DifferentiableAt ℝ (fun a=>φ a u) r)
    (labels : ∀a∈I,∀v∈J,∀u,(D a).position v u=(B a).position v (φ a u))
    (registered : ∀a∈I,C.position a=(D a).position t)
    (periodBD : (D r).period=(B r).period) (periodDC : (D r).period=C.period) :
    let γ:=C.position r
    let z:=Z r
    let S:=scalarArcJet γ z
    HasDerivAt (physicalLaunchEnergy B r) (∫u in (0:ℝ)..C.period,
      NormalJacobi.reducedForm (curvature γ u) (curvatureGradient γ u) (z u)
        (S 1 u) (S 2 u)*speed γ u) t := by
  apply (C.physicalLaunchEnergy_hasDerivAt D path sd flow hr ht registered periodDC).congr_of_eventuallyEq
  filter_upwards [(B r).time_open.mem_nhds ht] with v hv
  exact (physicalLaunchEnergy_relabel B D C.time_open sb hr central diff labels periodBD hv).symm

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.launchNormal_restart
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalLaunchEnergy_relabel
