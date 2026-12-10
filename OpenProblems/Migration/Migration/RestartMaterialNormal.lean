import Migration.RestartMaterialRelabel

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge.LabelMap
open Flow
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

theorem normal_eq {t:ℝ} (ht:t∈J) (x:ℝ) :
    Q.reparam.frameNormal t x=D.frameNormal t (Q.q t x) := by
  let γ:=D.position t
  let u:=Q.q t x
  have g:deriv γ u=speed γ u • tangent γ u :=
    (position_hasDerivAt (D.position_slice_smooth ht) (D.immersion t ht) u).deriv
  have n:normal (Q.reparam.position t) x=normal γ u :=
    congrArg (Complex.I*·) (congrFun (Q.tangent_eq ht) x)
  unfold SmoothPeriodicImmersion.frameNormal
  rw [Q.velocity_eq ht x,n]
  change inner ℝ (D.velocity t u+deriv (fun r=>Q.q r x) t • deriv γ u) (normal γ u)=_
  rw [g,inner_add_left,real_inner_smul_left,real_inner_smul_left,tangent_normal_orthogonal,mul_zero,mul_zero,add_zero]

/-- Under an arbitrary smooth increasing degree-one change of the moving
spatial labels, the actual immersion continues to satisfy the elastic normal
velocity equation. The speed of the new labels only contributes tangentially. -/
theorem elastic (flow:D.HasElasticNormalVelocity) : Q.reparam.HasElasticNormalVelocity := by
  intro t ht x
  rw [Q.normal_eq ht x,flow t ht,Q.force_eq ht]
  rfl

end MigrationGeometry.RestartDuhamel.MaterialGauge.LabelMap
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.LabelMap.elastic
