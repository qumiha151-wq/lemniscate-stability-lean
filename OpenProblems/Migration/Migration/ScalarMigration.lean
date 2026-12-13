import Migration.ScalarRoute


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
variable (a : Archive) (small : a.Small)

/-- The argument now needs only the angular polynomials as reference
data. The last condition still concerns actual restarted solutions. -/
structure Tests : Prop where
  scalar : AllPass (a.pieces small)
  energy : a.Energy
  source : ∀ j ≤ 453, (a.pieces small j).Source j
  tube : ∀ j ≤ 453, Panel.Tube (a.P small) referenceRoot j

theorem terminal (h : AllPass (a.pieces small)) :
    (a.P small 0).ρ 0 ≤ 19/2 ∧ ∀ x, ((a.P small 0).Y 0 x).im ≤ -(7/1000) :=
  ⟨h.final_scale,h.top (a.profile small)⟩

theorem migration (h : a.Tests small) :
    StrictMigration ((a.P small 453).t (a.P small 453).S) := by
  obtain ⟨sc,top⟩ := a.terminal small h.scalar
  refine migration_of_panels (n:=453) (a.P small) (d:=Panel.allowance)
    (fun j hj => a.step small h.scalar h.energy hj (h.source j hj) (h.tube j hj))
    (a.aligned small) (AngularPiece.zero _ _) sc top ?_ (AngularPiece.scale _ _)
    (a.base small) (a.raw small)
  exact Panel.full_allowance.le.trans (by norm_num)

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.terminal
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.migration
