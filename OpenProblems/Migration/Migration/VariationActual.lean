import Migration.VariationSingle
import Migration.ContinuationActual

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Positive-time smoothness in the original label, keeping the entire
orbit and the absolute translation of the certified launch. -/
theorem RealizesPhase.joint {X : ℝ → ℝ → ℂ} (rep : RealizesPhase X) :
    ContDiffOn ℝ ∞ (Function.uncurry X) ((Ioi 0 : Set ℝ) ×ˢ univ) := by
  have pos : 0 < launchRadius := by linarith only [initial_speed]
  obtain ⟨onto,sm,hp,_⟩ := label_regular
  apply smooth_before_label onto sm hp
  exact single_smooth (X:=fun t => X t ∘ label) label_curve_periodic pos
    phase_periodic phase_smooth initial_tangent rep

theorem actual_smooth :
    ∃ z clock X A, PhysicalRun z clock X A ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X A) ∧ RealizesPhase X ∧
      ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.period = PhysicalModes.period ∧
        D.HasElasticNormalVelocity ∧ ∀ t : ℝ, 0<t → D.frameTangential t = A t := by
  obtain ⟨z,c,X,A,run,motion,rep⟩ := actual_complete
  exact ⟨z,c,X,A,run,motion,rep,as_immersion_full motion rep.joint⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.RealizesPhase.joint
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.actual_smooth
