import Migration.LabelRms

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


/-- The actual physical solution reconstructed from the prescribed initial curve. -/
def StrictMigration (T : ℝ) : Prop :=
  0 < T ∧ ∃ z clock X U, PhysicalRun z clock X U ∧
    (∀ t : ℝ, 0<t → ElasticSlab curve t X U) ∧ RealizesPhase X ∧
    (∀ x, 0 < (X 0 x).im) ∧ (∀ x, (X T x).im < -(1/1000)) ∧
    ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = X ∧ D.HasElasticNormalVelocity

theorem migration_of_panels {n : ℕ} (P : ℕ → Panel) {d : ℕ → ℝ}
    (steps : ∀ j ≤ n, Segment ((P j).seen 0) ((P j).seen (P j).S) (d j))
    (joins : ∀ i < n, (P i).Joins (P (i+1)))
    (zero : (P 0).t 0 = 0)
    (radius : (P 0).ρ 0 ≤ 19/2)
    (top : ∀ x, ((P 0).Y 0 x).im ≤ -(7/1000))
    (total : (∑ j ∈ Finset.range (n+1), d j) ≤ 1/200000)
    (sc : (P n).ρ (P n).S = 8)
    (an : (P n).b (P n).S = curve 0)
    (ph : (P n).f (P n).S = rawInitial) :
    StrictMigration ((P n).t (P n).S) := by
  have ht := (P n).positive (P n).S ⟨(P n).size,le_rfl⟩
  obtain ⟨c,pr,un,len,hi⟩ := (P 0).first zero radius top
  refine ⟨ht,migration_of_segments (Y := fun i => (P i).seen 0)
    (Z := fun i => (P i).seen (P i).S) steps ?_ c pr un len hi total
    ((P n).last sc an ph) ht rfl⟩
  intro i hi
  exact le_of_eq (congrArg (HeightWeight.moment 320000) (joins i hi).agree.symm)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_panels
