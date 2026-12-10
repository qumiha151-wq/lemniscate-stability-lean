import Migration.RestartGaugeMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

/-- Time-dependent translation of the normalized circular coordinate. -/
def shift (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) : SmoothPeriodicImmersion J where
  time_open:=D.time_open
  period:=D.period
  period_pos:=D.period_pos
  position:=fun r s=>D.position r (s+φ r)
  joint_smooth:=by
    have fst : MapsTo (Prod.fst:ℝ×ℝ→ℝ) (J ×ˢ (univ:Set ℝ)) J := fun _ h=>h.1
    exact D.joint_smooth.comp (contDiffOn_fst.prodMk
      (contDiffOn_snd.add (sm.comp contDiffOn_fst fst))) (fun z hz=>⟨hz.1,mem_univ _⟩)
  periodic:=by
    intro t ht s
    simpa only [add_right_comm s D.period (φ t)] using D.periodic t ht (s+φ t)
  immersion:=by
    intro t ht s
    rw [deriv_comp_add_const]
    exact D.immersion t ht _

private theorem shift_tangent (γ:ℝ→ℂ) (a:ℝ) :
    tangent (fun y=>γ (y+a))=(fun y=>tangent γ (y+a)) := by
  funext y
  simp only [tangent,arcDerivative,speed,deriv_comp_add_const]

private theorem shift_curvature (γ:ℝ→ℂ) (a:ℝ) :
    curvature (fun y=>γ (y+a))=(fun y=>curvature γ (y+a)) := by
  funext y
  simp only [curvature,shift_tangent,deriv_comp_add_const,speed]

private theorem shift_force (γ:ℝ→ℂ) (a:ℝ) :
    force (fun y=>γ (y+a))=(fun y=>force γ (y+a)) := by
  have cg : curvatureGradient (fun y=>γ (y+a))=(fun y=>curvatureGradient γ (y+a)) := by
    funext y
    simp only [curvatureGradient,arcDerivative,shift_curvature,speed,deriv_comp_add_const]
  funext y
  simp only [force,curvatureSecond,arcDerivative,shift_curvature,cg,speed,deriv_comp_add_const]

theorem shift_velocity (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) {t:ℝ} (ht:t∈J) (s:ℝ) :
    (shift D φ sm).velocity t s=D.velocity t (s+φ t)+
      deriv φ t • deriv (D.position t) (s+φ t) := by
  let G:=fun z:ℝ×ℝ=>D.position z.1 z.2
  let b:=s+φ t
  have ob:=D.time_open.prod (isOpen_univ : IsOpen (univ:Set ℝ))
  have dg : DifferentiableAt ℝ G (t,b) := (D.joint_smooth.differentiableOn (by simp) (t,b)
    ⟨ht,mem_univ _⟩).differentiableAt (ob.mem_nhds ⟨ht,mem_univ _⟩)
  have dφ:HasDerivAt φ (deriv φ t) t :=
    ((sm.differentiableOn (by simp) t ht).differentiableAt (D.time_open.mem_nhds ht)).hasDerivAt
  have pair:HasDerivAt (fun r:ℝ=>(r,s+φ r)) (1,deriv φ t) t :=
    (hasDerivAt_id t).prodMk (dφ.const_add s)
  have d:=dg.hasFDerivAt.comp_hasDerivAt t pair
  change deriv (G ∘ (fun r:ℝ=>(r,s+φ r))) t=_
  rw [d.deriv]
  have split : ((1,deriv φ t):ℝ×ℝ)=(1,0)+deriv φ t • (0,1) := by ext <;> simp
  rw [split,map_add,map_smul]
  have a:=deriv_time_eq_partialTime dg
  have c:=deriv_space_eq_partialSpace dg
  change D.velocity t b= fderiv ℝ G (t,b) (1,0) at a
  change deriv (D.position t) b=fderiv ℝ G (t,b) (0,1) at c
  rw [←a,←c]

theorem shift_frame (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) {t:ℝ} (ht:t∈J) (s:ℝ) :
    (shift D φ sm).frameTangential t s=D.frameTangential t (s+φ t)+deriv φ t*speed (D.position t) (s+φ t) ∧
    (shift D φ sm).frameNormal t s=D.frameNormal t (s+φ t) := by
  let b:=s+φ t
  let γ:=D.position t
  have g : deriv γ b=speed γ b • tangent γ b :=
    (position_hasDerivAt (D.position_slice_smooth ht) (D.immersion t ht) b).deriv
  have tng:tangent ((shift D φ sm).position t) s=tangent γ b:=congrFun (shift_tangent γ (φ t)) s
  have nor:normal ((shift D φ sm).position t) s=normal γ b:=congrArg (Complex.I*·) tng
  have unit : inner ℝ (tangent γ b) (tangent γ b)=1 := by
    rw [real_inner_self_eq_norm_sq,tangent_unit (D.immersion t ht),one_pow]
  unfold SmoothPeriodicImmersion.frameTangential SmoothPeriodicImmersion.frameNormal
  rw [shift_velocity D φ sm ht s,tng,nor]
  constructor
  · change inner ℝ (D.velocity t b+deriv φ t • deriv γ b) (tangent γ b)=_
    rw [g,inner_add_left,real_inner_smul_left,real_inner_smul_left,unit,mul_one]
  · change inner ℝ (D.velocity t b+deriv φ t • deriv γ b) (normal γ b)=_
    rw [g,inner_add_left,real_inner_smul_left,real_inner_smul_left,tangent_normal_orthogonal,mul_zero,mul_zero,add_zero]

theorem shift_flow (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) (flow:D.HasElasticNormalVelocity) :
    (shift D φ sm).HasElasticNormalVelocity := by
  intro t ht s
  rw [(shift_frame D φ sm ht s).2,flow t ht]
  exact congrArg Neg.neg ((congrFun (shift_force (D.position t) (φ t)) s).symm)

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.shift_flow
