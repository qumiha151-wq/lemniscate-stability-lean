import Migration.GaugeAngles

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
variable {a : Archive} (e : a.Evidence) (t : a.AngleRows)
include e t

theorem AngleRows.chord {j : ℕ} (hj : j ≤ 453) {v : ℝ} (hv : v ∈ Icc 0 (a.P e.small j).S) :
    ‖centreDir (a.P e.small j).f v‖ ≤ 1/10^18 :=
  ((e.build t.regular).close hj hv).trans (Book.sheet.tiny _ hj).2

theorem AngleRows.geometry : Geometry (a.P e.small) (frames (a.P e.small)) := by
  have p := (e.build t.regular).plan Book.limits
  refine ⟨fun _ _ => Panel.continuous_profile _ _,fun _ hj _ hv => t.quadratic hj hv,?_,?_⟩
  · intro i hi s hs j hj v hv ord close
    have w := p.window hi hj hs hv ord close (fun less => by
      have w : (a.P e.small (i+1)).S = LabelRate.h (453-(i+1)) := a.widths e.small _ less
      rw [w]
      exact (Book.bounds less).2.2)
    have le := scale_window hi w
    exact ((t.template hj hv).expand (scale_pos hj) le).nearby hv (t.chord e hj hv)
      (root_positive _ hi) (root_positive _ hj) ((scale_ratio hj).trans
        (mul_le_mul_of_nonneg_left le (by norm_num)))
  · intro j hj v hv
    exact Panel.initial_shift hv (t.chord e hj hv) (by linarith only [(mesh_roots _ hj).1])
      (Book.limits j hj).1 ((t.template hj hv).expand (scale_pos hj) (scale_le j)).toTemplate

/-- Neither pairs of cells nor projected third derivatives occur in the
hypotheses. The remaining tests concern a single raw angular polynomial
at a time, with the matrix field on the same cell. -/
theorem Evidence.separates :
    StrictMigration ((a.P e.small 453).t (a.P e.small 453).S) :=
  e.strict t.regular (t.geometry e)

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.AngleRows.chord
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.AngleRows.geometry
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Evidence.separates
