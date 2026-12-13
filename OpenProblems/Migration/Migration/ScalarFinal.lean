import Migration.ScalarCover
import Migration.ScalarCertified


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


namespace Archive

/-- The only archive-to-table premises are finite identities and bounds
on the Fourier coefficients of each knot and higher time mode. -/
def Covered (a : Archive) : Prop := ∀ j ≤ 453, Nonempty (a.Cover j)

namespace Covered
variable {a : Archive} (c : a.Covered)
include c

theorem small : a.Small := by
  intro j hj s hs
  obtain ⟨w⟩ := c j hj
  exact w.closed hj s hs (Moments.model_mean _ (totals hj).2.2)

theorem energy : a.Energy := by
  intro j hj s hs
  obtain ⟨w⟩ := c j hj
  exact w.integrated hj s (Ioc_subset_Icc_self hs)

/-- Strict migration of the original smooth physical solution follows
once the two local scalar bounds, normalized source estimate, and
restarted-orbit comparison have been established for the covered archive. -/
theorem strict (rates : AllPass (a.pieces c.small))
    (mass : ∀ j ≤ 453, (a.pieces c.small j).Source j)
    (growth : ∀ j ≤ 453, Panel.Tube (a.P c.small) referenceRoot j) :
    StrictMigration ((a.P c.small 453).t (a.P c.small 453).S) :=
  a.migration c.small ⟨rates,c.energy,mass,growth⟩

end Covered
end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Covered.small
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Covered.energy
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Covered.strict
