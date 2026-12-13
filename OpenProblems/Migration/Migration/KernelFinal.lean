import Migration.KernelUniform
import Migration.KernelAction


noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


open AngularPiece


open LocalRate

namespace Archive

/-- The same matrix, curvature, and second-derivative bounds are
sufficient across the entire archive. The strict improvement for
actual orbits and the reference inputs still have to be supplied. -/
theorem Funding.uniform_strict {a : Archive} {b : ℕ → Account}
    (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (short : ∀ j ≤ 453, (a.tail j).length ≤ 15)
    {u : ℕ → ℝ → ℝ → ℝ} (data : Panel.UniformData (a.P cover.small) referenceRoot u)
    (step : Panel.Plan (a.P cover.small) referenceRoot → Peaks (a.P cover.small) →
      Panel.Improves (a.P cover.small) referenceRoot
        (Panel.Interior (a.P cover.small) referenceRoot u)
        (Panel.Enclosure (a.P cover.small) referenceRoot u)) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) := by
  have p := f.plan c cover
  have peaks : Peaks (a.P cover.small) :=
    fun j hj => f.peak_root c cover.small j hj (short j hj)
  exact f.strict c cover (p.tested_tubes (data.gate p root_positive) (step p peaks))

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.uniform_strict
