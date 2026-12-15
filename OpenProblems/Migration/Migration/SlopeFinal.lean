import Migration.SlopeSource
import Migration.SlopeStrict
import Migration.SlopeReady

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

/-- Shape and error tests refer exclusively to the proposed reference.
There is no assumption about nonlinear stability or the unknown solution. -/
structure ReferenceTests (P : ℕ → Panel) (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  joint : ∀ i ≤ 453, Continuous (Function.uncurry (u i))
  rows : ∀ i ≤ 453, ∀ s ∈ Ioo 0 (P i).S, Nonempty (Square.Uniform (referenceRoot i) (u i s))
  adjacent : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ l ≤ 453, ∀ v ∈ Icc 0 (P l).S,
    (P i).t s ≤ (P l).t v → (P l).t v-(P i).t s ≤ 16^4 * HeatBudget.span (referenceRoot i) →
    Panel.Nearby (P l) (u l v) (referenceRoot i) (referenceRoot l) v
  projection : Panel.CloseLaunch P referenceRoot u
  residual : Panel.Affordable P referenceRoot

/-- Conditional on finite reference data. Both strict improvements and
the entire first-contact argument are proved. -/
theorem Funding.reference_strict {a : Archive} {b : ℕ → Account}
    (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (short : ∀ j ≤ 453, (a.tail j).length ≤ 15)
    {u : ℕ → ℝ → ℝ → ℝ} (test : ReferenceTests (a.P cover.small) u) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) := by
  have d : Panel.Wide (a.P cover.small) referenceRoot u :=
    ⟨mesh_roots,Panel.archive_upper (c.all cover.small),test.adjacent⟩
  have data := d.make_data test.projection test.joint test.rows
  apply f.value_strict c cover short data d.scales.near
  intro p peaks
  exact p.improves_value d data (mesh_source p d peaks) test.residual test.projection

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.reference_strict
