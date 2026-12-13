import Migration.ContinuationNested
import Migration.ContinuationTracked
import Migration.ContinuationLabels

/-! The global solution and the initial certified comparison have the same
physical labels and the same Fourier data on the entire first slab. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery

theorem Tracked.global_physical {z : Spectrum width} (tr : Tracked z) :
    ∃ clock X A, PhysicalRun z clock X A ∧ ∀ T : ℝ, 0<T → ElasticSlab curve T X A := by
  have pos : 0 < launchRadius := by linarith only [initial_speed]
  obtain ⟨Y,B,c,motion,clock,tang⟩ :=
    tr.path.global_motion width_pos label_curve_periodic pos tr.velocity_start
  obtain ⟨onto,sm,p,shift⟩ := label_regular
  obtain ⟨X,A,slab,eq⟩ := global_original_labels onto sm p shift motion
  have ht : 0 < physicalTime z := lt_of_lt_of_le (by norm_num) tr.physical_time_bounds.1
  refine ⟨c,X,A,⟨tr,slab _ ht,clock.cont,clock.start,clock.finish,?_⟩,slab⟩
  intro t ht
  rw [eq]
  exact ⟨(clock.read t ht).1,(clock.read t ht).2,tang t ht⟩

theorem global_physical_interval :
    width = 1/2^43 ∧
    ∃ (z : Spectrum width) (clock : ℝ → ℝ) (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ),
      PhysicalRun z clock X A ∧
      (∀ T : ℝ, 0<T → ElasticSlab curve T X A) ∧
      45/10^11 ≤ physicalTime z ∧ physicalTime z ≤ 6/10^10 ∧
      (∃ d, 0 < d ∧ d ≤ physicalTime z ∧ ∀ t ∈ Icc 0 d, ∀ s, 1/2000 < (X t s).im) ∧
      (∀ t ∈ Icc 0 (physicalTime z),
        let u := clock t
        let r := metric z u
        7.95 ≤ r ∧ r ≤ 8.45 ∧
        (∀ x, JetBounds z u x ∧ GeometryBounds (X t) r u x) ∧
        (∀ x ∈ Icc 0 PhysicalModes.period,
          ‖X t (label x) - X t (label 0) - referenceChord u r x‖ < 0.00000032)) ∧
      ‖encode Kbound (slice z (endTime width_pos) -
        slice (archivePath 3) (endTime duration_pos))‖ < 6/10^9 ∧
      (∀ x, GeometryBounds (X (physicalTime z)) (metric z width) width x) := by
  obtain ⟨z,tr⟩ := actual_spectrum
  obtain ⟨clock,X,A,run,slab⟩ := tr.global_physical
  obtain ⟨lo,hi⟩ := run.tracked.physical_time_bounds
  have start := run.motion.initial_height_window (fun s =>
    lt_of_lt_of_le (show (1:ℝ)/2000 < 1/1000 by norm_num) (certified_initial_height s))
  refine ⟨width_dyadic_exact,z,clock,X,A,run,slab,lo,hi,start,?_,run.tracked.terminal,?_⟩
  · intro t ht
    have hc := (run.data t ht).1
    obtain ⟨l,u⟩ := run.tracked.metric_bounds _ hc
    exact ⟨l,u,fun x => ⟨run.tracked.jets _ hc x,run.geometry t ht x⟩,run.chord t ht⟩
  · intro x
    have last := run.geometry _ (right_mem_Icc.mpr run.motion.1.le) x
    rwa [run.last] at last

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.global_physical_interval
