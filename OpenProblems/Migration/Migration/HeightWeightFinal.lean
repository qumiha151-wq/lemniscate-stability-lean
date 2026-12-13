import Migration.HeightWeightChain
import Migration.HeightWeightSeparation

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Parametric.HeightWeight

/-- Piecewise version. Only weighted integrals must be compared at
the joins. The final solution is identified in the original parameter. -/
theorem migration_of_segments
    {n : ℕ} {Y Z : ℕ → ℝ → ℂ} {d : ℕ → ℝ} {R T : ℝ}
    (pieces : ∀ j ≤ n, Segment (Y j) (Z j) (d j))
    (joint : ∀ j < n, moment 320000 (Y (j+1)) ≤ moment 320000 (Z j))
    (c : Continuous (Y 0)) (pr : 0 ≤ R) (un : ∀ x, speed (Y 0) x = R)
    (len : PhysicalModes.period * R ≤ 60)
    (top : ∀ x, (Y 0 x).im ≤ -(7/1000))
    (total : (∑ j ∈ Finset.range (n+1), d j) ≤ 1/200000)
    {G : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}
    (orb : CompleteOrbit (curve ∘ label) launchRadius phase G A)
    (ht : 0<T) (last : Z n = G T) :
    ∃ z clock X U, PhysicalRun z clock X U ∧
      (∀ t : ℝ, 0<t → ElasticSlab curve t X U) ∧ RealizesPhase X ∧
      (∀ x, 0 < (X 0 x).im) ∧ (∀ x, (X T x).im < -(1/1000)) ∧
      ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.HasElasticNormalVelocity := by
  have height := (Segment.chain pieces joint).below c pr un len top total
  obtain ⟨z,q,X,U,run,all,rep,D,eq,_,flow,_⟩ := actual_smooth
  refine ⟨z,q,X,U,run,all,rep,?_,?_,D,eq,flow⟩
  · intro x
    rw [run.motion.2.1]
    exact lt_of_lt_of_le (by norm_num) (certified_initial_height x)
  intro y
  obtain ⟨x,rfl⟩ := label_regular.1 y
  change ((X T ∘ label) x).im < _
  rw [rep.agree orb ht,←last]
  exact height x

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_segments
