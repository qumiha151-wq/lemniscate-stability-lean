import Migration.RestartMaterialInverse
import Migration.RestartMaterialNormal

noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

def uniformRadius (P t:ℝ):=arc D t D.period/P
def uniformLabel (P t x:ℝ):=invArc D t (uniformRadius D P t*x)

theorem uniformRadius_smooth (P:ℝ) : ContDiffOn ℝ ∞ (uniformRadius D P) J :=
  (show ContDiffOn ℝ ∞ (fun t=>arc D t D.period) J from
    joint_smooth_time_slice (f:=arc D) (material_arclength_smooth D) D.period).div_const P

theorem uniformRadius_eq_length {t:ℝ} (ht:t∈J) (P:ℝ) :
    uniformRadius D P t=(D.materialSlice ht).length/P := rfl

theorem uniformRadius_pos {t P:ℝ} (ht:t∈J) (hP:0<P) : 0<uniformRadius D P t :=
  div_pos (D.materialSlice ht).length_pos hP

theorem uniformLabel_smooth (P:ℝ) : ContDiffOn ℝ ∞ (Function.uncurry (uniformLabel D P))
    (J ×ˢ (univ:Set ℝ)) := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  have ρ:ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>uniformRadius D P z.1) Ω:=
    (uniformRadius_smooth D P).comp (s:=Ω) contDiffOn_fst (fun _ hz=>hz.1)
  exact (invArc_joint_smooth D).comp (contDiffOn_fst.prodMk (ρ.mul contDiffOn_snd)) (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem uniformLabel_period {t P:ℝ} (ht:t∈J) (hP:0<P) (x:ℝ) :
    uniformLabel D P t (x+P)=uniformLabel D P t x+D.period := by
  have len:uniformRadius D P t*P=(D.materialSlice ht).length := by
    rw [uniformRadius_eq_length D ht]
    field_simp
  simp only [uniformLabel,invArc_on D ht,mul_add,len]
  exact (D.materialSlice ht).inverse_add_length _

theorem uniformLabel_deriv {t:ℝ} (ht:t∈J) (P x:ℝ) :
    HasDerivAt (uniformLabel D P t)
      ((speed (D.position t) (uniformLabel D P t x))⁻¹*uniformRadius D P t) x := by
  unfold uniformLabel
  rw [invArc_on D ht]
  simpa only [mul_one,Function.comp_def,SmoothPeriodicImmersion.materialSlice] using
    ((D.materialSlice ht).inverse_hasDerivAt (uniformRadius D P t*x)).comp x
    ((hasDerivAt_id x).const_mul (uniformRadius D P t))

def uniformMap {P:ℝ} (hP:0<P) : LabelMap D where
  period:=P
  period_pos:=hP
  q:=uniformLabel D P
  smooth:=uniformLabel_smooth D P
  degreeOne:=fun _ ht=>uniformLabel_period D ht hP
  positive:=by
    intro t ht x
    rw [(uniformLabel_deriv D ht P x).deriv]
    exact mul_pos (inv_pos.mpr (speed_pos (D.immersion t ht) _)) (uniformRadius_pos D ht hP)

/-- The speed of the actual reparametrized family is exactly the material
length of the given slice divided by the chosen parameter period. -/
theorem uniformMap_speed {P t:ℝ} (hP:0<P) (ht:t∈J) (x:ℝ) :
    speed ((uniformMap D hP).reparam.position t) x=(D.materialSlice ht).length/P := by
  let Q:=uniformMap D hP
  change speed (D.position t ∘ Q.q t) x=_
  rw [relabel_speed ((D.position_slice_smooth ht).differentiable (by simp))
    ((joint_smooth_space_slice Q.smooth ht).differentiable (by simp)) (Q.positive t ht)]
  change deriv (uniformLabel D P t) x*speed (D.position t) (uniformLabel D P t x)=_
  rw [(uniformLabel_deriv D ht P x).deriv,←uniformRadius_eq_length D ht]
  field_simp [(speed_pos (D.immersion t ht) (uniformLabel D P t x)).ne']

theorem uniformMap_uniform {P:ℝ} (hP:0<P) : NativeGauge.Uniform (uniformMap D hP).reparam := by
  intro t ht x
  exact (uniformMap_speed D hP ht x).trans (uniformMap_speed D hP ht 0).symm

theorem uniformMap_elastic {P:ℝ} (hP:0<P) (flow:D.HasElasticNormalVelocity) :
    (uniformMap D hP).reparam.HasElasticNormalVelocity := (uniformMap D hP).elastic flow

end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.uniformMap_speed
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.uniformMap_elastic
