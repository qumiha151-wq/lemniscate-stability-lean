import PenalizedMigration.Carrier.RecoverPosition

/-! # The reconstructed zero-penalty clock measures actual elapsed time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open GeometricRate
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t : ℝ}
variable {c : ℝ → ℝ}
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

variable (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (k : Timing D a b h c)
    (f : Family h m (observed D a c) A M)
include p u i k f

theorem Gauge.recover_time (j : t ∈ Icc 0 h) :
    elapsed (scaleR (NativeGauge.radius D a) (A 0) (M 0)) t = c t - a := by
  apply same_path (f.elapsed_cont _ 0) (k.cont.sub continuous_const).continuousOn _ _ j
  · rw [Pi.sub_apply,k.start,sub_self,elapsed_zero]
  intro s v
  refine ⟨_,f.elapsed_rate _ 0 v,?_⟩
  rw [p.recover_radius u i k f (Ioo_subset_Icc_self v)]
  exact (k.rate _ v).sub_const _

theorem Gauge.observation (j : t ∈ Icc a b) :
    ∃ v ∈ Icc 0 h, elapsed (scaleR (NativeGauge.radius D a) (A 0) (M 0)) v = t - a ∧
      nativeX (D.position a 0) (NativeGauge.radius D a) (observed D a c) v =
        D.position t := by
  have y : t ∈ Icc (c 0) (c h) := by rwa [k.start,k.finish]
  obtain ⟨v,d,e⟩ := intermediate_value_Icc k.pos.le k.cont.continuousOn y
  exact ⟨v,d,by rw [p.recover_time u i k f d,e],by rw [p.recover_position u i k f d,e]⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.recover_time
#print axioms MigrationGeometry.Carrier.Winding.Gauge.observation
