import Migration.MaterialTimeUnfold

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow NativeGauge

variable (F:SmoothPeriodicImmersion (univ:Set ℝ)) {a b:ℝ} (ab:a<b)

/-- The same normalized image in physical time. The inverse fold is smooth
on the open interval and merely continuous at its two endpoints. -/
def physical : SmoothPeriodicImmersion (Ioo a b) where
  time_open:=isOpen_Ioo
  period:=F.period
  period_pos:=F.period_pos
  position:=fun t=>F.position (unfoldTime a b t)
  joint_smooth:=F.joint_smooth.comp
    (((unfold_smooth ab).comp contDiffOn_fst (fun _ hz=>hz.1)).prodMk contDiffOn_snd)
    (fun _ _=>⟨mem_univ _,mem_univ _⟩)
  periodic:=fun _ _=>F.periodic _ (mem_univ _)
  immersion:=fun _ _=>F.immersion _ (mem_univ _)

theorem physical_velocity {t:ℝ} (ht:t∈Ioo a b) (x:ℝ) :
    (physical F ab).velocity t x=deriv (unfoldTime a b) t • F.velocity (unfoldTime a b t) x := by
  have du:=((unfold_smooth ab).differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have df:=joint_smooth_time_hasDerivAt F.time_open F.joint_smooth (mem_univ (unfoldTime a b t)) x
  exact (df.scomp t du.hasDerivAt).deriv

theorem physical_elastic
    (flow:∀u∈Ioo 0 Real.pi,∀x,F.frameNormal u x=((b-a)*Real.sin u/2)*(-force (F.position u) x)) :
    (physical F ab).HasElasticNormalVelocity := by
  intro t ht x
  have normalRate : (physical F ab).frameNormal t x=
      deriv (unfoldTime a b) t * F.frameNormal (unfoldTime a b t) x := by
    unfold SmoothPeriodicImmersion.frameNormal
    rw [physical_velocity F ab ht x,real_inner_smul_left]
    rfl
  rw [normalRate,flow _ (unfold_interior ab ht),←mul_assoc,unfold_deriv_cancels ab ht,one_mul]
  rfl

theorem physical_mean (zero:∀u,mean F (F.frameTangential u)=0)
    {t:ℝ} (ht:t∈Ioo a b) :
    mean (physical F ab) ((physical F ab).frameTangential t)=0 := by
  have identity : (physical F ab).frameTangential t=
      fun x=>deriv (unfoldTime a b) t * F.frameTangential (unfoldTime a b t) x := by
    funext x
    unfold SmoothPeriodicImmersion.frameTangential
    rw [physical_velocity F ab ht x,real_inner_smul_left]
    rfl
  rw [identity]
  change (∫ x in 0..F.period, deriv (unfoldTime a b) t * F.frameTangential (unfoldTime a b t) x)/F.period=0
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  change deriv (unfoldTime a b) t * mean F (F.frameTangential (unfoldTime a b t))=0
  rw [zero,mul_zero]

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.physical_elastic
#print axioms MigrationGeometry.RestartDuhamel.OneSided.physical_mean
