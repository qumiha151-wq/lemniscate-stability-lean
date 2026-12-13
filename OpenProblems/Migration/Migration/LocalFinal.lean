import Migration.LocalEncoding
import Migration.LocalCriterion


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

/-- For each of the 454 rows the three trial series can have
different degrees and spatial supports. -/
def Checks (a : Archive) : Prop := ∀ j ≤ 453, ∃ q V W,
  Check (LabelRate.h (453-j)) (a.encoded j) (Twin.row j) q V W

theorem Checks.all {a : Archive} (c : a.Checks) (small : a.Small) :
    AllPass (a.pieces small) := by
  intro j hj
  obtain ⟨q,V,W,h⟩ := c j hj
  rw [← a.widths small j hj] at h
  apply h.pass
  intro s x
  rw [a.angles small j hj,a.widths small j hj]
  exact a.encoded_eq hj s x

/-- The two scalar differential inequalities have been removed from
the continuous hypotheses. The source and the nonlinear tube remain. -/
theorem Checks.strict {a : Archive} (c : a.Checks) (cover : a.Covered)
    (mass : ∀ j ≤ 453, (a.pieces cover.small j).Source j)
    (growth : ∀ j ≤ 453, Panel.Tube (a.P cover.small) referenceRoot j) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) :=
  cover.strict (c.all cover.small) mass growth

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Checks.all
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Checks.strict
