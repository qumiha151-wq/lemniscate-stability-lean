import Migration.ClockworkArchive
import Migration.ClockworkPeak
import Migration.ClockworkSupport
import Migration.ClockworkExclude
import Migration.ClockworkEstimate
import Migration.ClockworkInterpolation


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

variable {a : Archive} {b : ℕ → Account}

/-- A simpler criterion when a shape estimate is directly available.
It is enough to prove it under the length comparison. -/
theorem Funding.shape_strict (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (shape : Panel.Shapes (a.P cover.small) referenceRoot) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) :=
  f.strict c cover ((f.plan c cover).tubes root_positive shape)

/-- The peak bound comes from the same integral as the total budget.
Only the maximum number of time terms matters. -/
def Peaks (P : ℕ → Panel) : Prop :=
  ∀ j ≤ 453, ∀ s ∈ Icc 0 (P j).S, (P j).S * Real.sqrt ((P j).loadMass s / period) ≤
    195 * (5/4) * Panel.load (453-j)

/-- A first-contact criterion, with the reference matrix conditions
independent of actual orbits. The improvement is still a hypothesis. -/
theorem Funding.contact_strict (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (short : ∀ j ≤ 453, (a.tail j).length ≤ 15)
    {u : ℕ → ℝ → ℝ → ℝ} (models : Panel.Models (a.P cover.small) referenceRoot u)
    (start : Panel.StartsInside (a.P cover.small) referenceRoot u)
    (step : Panel.Plan (a.P cover.small) referenceRoot → Peaks (a.P cover.small) →
      Panel.Improvement (a.P cover.small) referenceRoot u) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) := by
  have p := f.plan c cover
  have peaks : Peaks (a.P cover.small) :=
    fun j hj => f.peak_root c cover.small j hj (short j hj)
  have fit := models.support p root_positive
  have all := p.exclude root_positive models fit start (step p peaks)
  apply f.shape_strict c cover
  intro j hj v hv _
  exact fit j hj v hv (all j hj v (Ioo_subset_Icc_self hv)).extract.1

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.shape_strict
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.contact_strict
