import Migration.MildValue
import Migration.MildRoots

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

/-- A conditional criterion for separation. The second derivative on the
current orbit is recovered from the closed bounds. The step still has to
establish strict improvement of the value of curvature. -/
theorem Funding.value_strict {a : Archive} {b : ℕ → Account}
    (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (short : ∀ j ≤ 453, (a.tail j).length ≤ 15)
    {u : ℕ → ℝ → ℝ → ℝ} (data : Panel.UniformData (a.P cover.small) referenceRoot u)
    (near : Panel.Neighbors (a.P cover.small) referenceRoot u)
    (step : Panel.Plan (a.P cover.small) referenceRoot → Peaks (a.P cover.small) →
      Panel.ImprovesValue (a.P cover.small) referenceRoot u) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) := by
  apply f.uniform_strict c cover short data
  intro p h
  exact p.upgrade ⟨root_range,Panel.archive_upper (c.all cover.small),near⟩ (step p h)

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.value_strict
