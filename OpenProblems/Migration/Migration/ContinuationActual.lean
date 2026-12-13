import Migration.ContinuationOrbit
import Migration.ContinuationReference

/-! The exact initial curve has one global solution containing every native
trajectory arising from the same projected phase. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery


set_option maxHeartbeats 1600000

/-- Agreement includes the absolute translation and the inverse label. -/
def RealizesPhase (X : ℝ → ℝ → ℂ) : Prop :=
  ∀ {h : ℝ} {ψ : ℝ → ℝ → ℝ}, 0 < h → PhasePath h ψ → ψ 0 = phase →
    ∀ u ∈ Icc 0 h,
      X (runTime launchRadius ψ u) ∘ label = nativeX (curve (label 0)) launchRadius ψ u

theorem actual_complete :
    ∃ z clock X A, PhysicalRun z clock X A ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X A) ∧ RealizesPhase X := by
  obtain ⟨z,tr⟩ := actual_spectrum
  have pos : 0 < launchRadius := by linarith only [initial_speed]
  obtain ⟨Y,B,all⟩ := complete_orbit label_curve_periodic pos phase_periodic phase_smooth initial_tangent
  obtain ⟨onto,sm,p,shift⟩ := label_regular
  obtain ⟨X,A,slab,eq⟩ := global_original_labels onto sm p shift all.motion
  have realX : RealizesPhase X := by
    intro h ψ hh path init u hu
    rw [eq]
    exact all.realize hh path init u hu
  obtain ⟨c,clock,_,tang⟩ := tr.path.canonical width_pos label_curve_periodic pos tr.velocity_start
  have ht : 0 < physicalTime z := lt_of_lt_of_le (by norm_num) tr.physical_time_bounds.1
  refine ⟨z,c,X,A,⟨tr,slab _ ht,clock.cont,clock.start,clock.finish,?_⟩,slab,realX⟩
  intro t it
  obtain ⟨hc,hc'⟩ := clock.read t it
  refine ⟨hc,hc',?_⟩
  have e := realX width_pos tr.path tr.native.1 (c t) hc
  rw [hc'] at e
  rw [e]
  exact tang t it

/-- A reduction only. Its extra hypothesis is the missing terminal-height
estimate for a genuine finite trajectory, including the base point. -/
theorem migration_of_terminal {h : ℝ} {ψ : ℝ → ℝ → ℝ} (hh : 0<h)
    (path : PhasePath h ψ) (start : ψ 0=phase)
    (terminal : ∀ x∈Icc 0 PhysicalModes.period,
      (nativeX (curve (label 0)) launchRadius ψ h x).im < 0) :
    ∃ z c X A, PhysicalRun z c X A ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X A) ∧
      (∀ x, 0 < (X 0 x).im) ∧ 0 < runTime launchRadius ψ h ∧
      ∀ x, (X (runTime launchRadius ψ h) x).im < 0 := by
  obtain ⟨z,c,X,A,run,slab,agree⟩ := actual_complete
  have pos : 0 < launchRadius := by linarith only [initial_speed]
  have ht : 0 < runTime launchRadius ψ h :=
    (runTime_zero launchRadius ψ).symm.trans_lt (path.clock_strict pos hh)
  refine ⟨z,c,X,A,run,slab,?_,ht,?_⟩
  · intro x
    rw [run.motion.2.1]
    exact lt_of_lt_of_le (by norm_num) (certified_initial_height x)
  intro x
  obtain ⟨s,rfl⟩ := label_regular.1 x
  let t := runTime launchRadius ψ h
  have per : Function.Periodic (X t ∘ label) PhysicalModes.period := by
    have px := ((slab t ht).2.2.2.1 t ⟨ht.le,le_rfl⟩).1
    intro y
    simp only [Function.comp_apply,label_regular.2.2.2]
    exact px _
  obtain ⟨y,hy,es⟩ := per.exists_mem_Ico₀ PhysicalModes.period_pos s
  change ((X t ∘ label) s).im < 0
  rw [es,show X t ∘ label = _ from agree hh path start h ⟨hh.le,le_rfl⟩]
  exact terminal y ⟨hy.1,hy.2.le⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.actual_complete
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_terminal
