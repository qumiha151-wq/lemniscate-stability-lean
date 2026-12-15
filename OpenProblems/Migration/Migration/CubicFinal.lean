import Migration.CubicClosing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive
variable {a : Archive}

def RegularAngles (a : Archive) : Prop :=
  ∀ i ≤ 453, ∀ s ∈ Icc 0 (LabelRate.h (453-i)), Panel.Template (referenceRoot i) (a.p i s)

theorem Evidence.build (e : a.Evidence) (regular : a.RegularAngles) :
    a.CheckedPath e.small Book.accounts Book.fees Book.sums := by
  refine ⟨e.checks.all e.small,Book.sheet,e.moment,?_⟩
  intro i hi s hs
  rw [a.widths e.small i hi] at hs
  rw [a.angles e.small i hi]
  exact regular i hi s hs

/-- A reduced criterion. No hypothesis concerning the auxiliary energy
and distance tables, the numerical accumulation, or any unknown exact
trajectory remains. The angular, scalar and geometric tests remain. -/
theorem Evidence.strict (e : a.Evidence) (regular : a.RegularAngles)
    {u : ℕ → ℝ → ℝ → ℝ} (test : Geometry (a.P e.small) u) :
    StrictMigration ((a.P e.small 453).t (a.P e.small 453).S) :=
  (e.build regular).strict Book.limits e.short test

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Evidence.build
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Evidence.strict
