import Migration.GaugeScale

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

def frames (P : ℕ → Panel) (j : ℕ) := (P j).profile (referenceRoot j)

/-- The estimates are wholly local to the given angle on a single cell. -/
structure AngleRows (a : Archive) : Prop where
  angle : ∀ j ≤ 453, ∀ v ∈ Icc 0 (LabelRate.h (453-j)),
    Panel.BufferedAngle (localScale j) (a.p j v)
  matrix : ∀ j ≤ 453, ∀ v ∈ Ioo 0 (LabelRate.h (453-j)),
    Nonempty (Square.Uniform (referenceRoot j)
      (fun x => iteratedDeriv 1 (a.p j v) x / referenceRoot j))

namespace AngleRows
variable {a : Archive} (t : a.AngleRows) {small : a.Small} {j : ℕ} {v : ℝ}
include t

theorem regular : a.RegularAngles := fun j hj v hv =>
  ((t.angle j hj v hv).expand (scale_pos hj) (scale_le j)).toTemplate

theorem template (hj : j ≤ 453) (hv : v ∈ Icc 0 (a.P small j).S) :
    Panel.BufferedAngle (localScale j) ((a.P small j).f v) := by
  change v ∈ Icc 0 (a.pieces small j).S at hv
  change Panel.BufferedAngle _ ((a.pieces small j).f v)
  rw [a.widths small _ hj] at hv
  rw [a.angles small _ hj]
  exact t.angle j hj v hv

theorem quadratic (hj : j ≤ 453) (hv : v ∈ Ioo 0 (a.P small j).S) :
    Nonempty (Square.Uniform (referenceRoot j) (frames (a.P small) j v)) := by
  change v ∈ Ioo 0 (a.pieces small j).S at hv
  change Nonempty (Square.Uniform _ (fun x =>
    iteratedDeriv 1 ((a.pieces small j).f v) x / referenceRoot j))
  rw [a.widths small _ hj] at hv
  rw [a.angles small _ hj]
  exact t.matrix j hj v hv

end AngleRows
end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.AngleRows.regular
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.AngleRows.template
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.AngleRows.quadratic
