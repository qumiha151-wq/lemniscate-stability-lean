import Migration.MaterialInteriorClock
import Migration.RestartMaterialNormalized

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)
theorem mean_after_shift (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) (uniform:Uniform D)
    {t:ℝ} (ht:t∈J) :
    mean (shift D φ sm) ((shift D φ sm).frameTangential t)=mean D (D.frameTangential t)+deriv φ t*radius D t := by
  let A:=D.frameTangential t
  let v:=deriv φ t*radius D t
  have idA : (shift D φ sm).frameTangential t=(fun s=>A (s+φ t)+v) := by
    funext s
    simpa only [uniform t ht] using (shift_frame D φ sm ht s).1
  have ca : Continuous (fun s=>A (s+φ t)) := (D.frameTangential_smooth ht).continuous.comp
    (continuous_id.add continuous_const)
  have rot : (∫s in (0:ℝ)..D.period,A (s+φ t))=(∫s in (0:ℝ)..D.period,A s) := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm D.period (φ t)] using (tangent_speed_periodic D ht).intervalIntegral_add_eq (φ t) 0
  rw [idA]
  change (∫s in (0:ℝ)..D.period,A (s+φ t)+v)/D.period=(∫s in (0:ℝ)..D.period,A s)/D.period+v
  rw [intervalIntegral.integral_add (f:=fun s=>A (s+φ t)) (g:=fun _:ℝ=>v)
    (ca.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),rot,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [D.period_pos.ne']


/-- The phase integral cancels tangential mean for any uniform smooth family. -/
theorem phase_zero_mean (uniform:Uniform D) (conn:OrdConnected J) {a:ℝ} (ha:a∈J)
    {t:ℝ} (ht:t∈J) :
    let C:=shift D (phase D a) (phase_smooth D conn ha)
    mean C (C.frameTangential t)=0 := by
  dsimp only
  rw [mean_after_shift D _ _ uniform ht,(phase_deriv D conn ha ht).deriv]
  unfold phaseRate
  field_simp [(radius_pos D ht).ne']
  ring

end MigrationGeometry.RestartDuhamel.NativeGauge

namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)
theorem normalized_interior {K:Set ℝ} (op:IsOpen K) (sub:K⊆J)
    (flow:∀t∈K,∀x,D.frameNormal t x= -force (D.position t) x) (conn:OrdConnected J)
    {a:ℝ} (ha:a∈J) :
    ∃C:SmoothPeriodicImmersion J,C.period=2*Real.pi ∧ (∀t∈K,∀x,C.frameNormal t x= -force (C.position t) x) ∧
      NativeGauge.Uniform C ∧ (∀t∈J,NativeGauge.mean C (C.frameTangential t)=0) ∧
      (∀t,∀ht:t∈J,∀x,speed (C.position t) x=(D.materialSlice ht).length/(2*Real.pi)) ∧
      (∀t∈J,range (C.position t)=range (D.position t)) ∧
      (∀x,C.position a x=D.position a (uniformLabel D (2*Real.pi) a x)) ∧
      (D.period=2*Real.pi → (∀u,speed (D.position a) u=speed (D.position a) 0) →
        C.position a=D.position a) := by
  let P:=2*Real.pi
  have hP:0<P:=by dsimp [P];positivity
  let Q:=uniformMap D hP
  let B:=Q.reparam
  let φ:=NativeGauge.phase B a
  let sm:=NativeGauge.phase_smooth B conn ha
  have start : φ a=0 := by simp [φ,NativeGauge.phase]
  let E:=MaterialAngle.onTime B op sub
  have fe : E.HasElasticNormalVelocity := by
    intro t ht x
    change Q.reparam.frameNormal t x= -force (Q.reparam.position t) x
    rw [Q.normal_eq (sub ht),flow t ht,Q.force_eq (sub ht)]
    rfl
  have flowC:=NativeGauge.shift_flow E φ (sm.mono sub) fe
  have uni:=uniformMap_uniform D hP
  refine ⟨NativeGauge.shift B φ sm,rfl,flowC,NativeGauge.shift_uniform B φ sm uni,
    fun _ ht=>NativeGauge.phase_zero_mean B uni conn ha ht,?_,?_,?_,?_⟩
  · intro t ht x
    change speed (fun y=>B.position t (y+φ t)) x=_
    simpa only [speed,deriv_comp_add_const] using uniformMap_speed D hP ht (x+φ t)
  · intro t ht
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨uniformLabel D P t (x+φ t),rfl⟩
    · rintro _ ⟨u,rfl⟩
      obtain ⟨x,hx⟩:=uniformLabel_onto D hP ht u
      refine ⟨x-φ t,?_⟩
      change D.position t (uniformLabel D P t (x-φ t+φ t))=D.position t u
      rw [sub_add_cancel,hx]
  · intro x
    change D.position a (uniformLabel D P a (x+φ a))=_
    rw [start,add_zero]
  · intro hp same
    funext x
    change D.position a (uniformLabel D P a (x+φ a))=D.position a x
    rw [start,add_zero,uniformLabel_eq_id D hP ha hp same]

end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.normalized_interior
