import Migration.GaugeLink
import Migration.GaugeClock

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

/-- A single spatial scale suffices for each uncorrected reference.
The capped minimum includes both sides of a possible seam. -/
def localScale (j : ℕ) :=
  min 250 (min (referenceRoot j)
    (min (referenceRoot (j-1)) (referenceRoot (min (j+1) 453))))

variable {i j : ℕ}

theorem scale_pos (hj : j ≤ 453) : 0 < localScale j :=
  lt_min (by norm_num) (lt_min (root_positive j hj)
    (lt_min (root_positive _ (by omega)) (root_positive _ (by omega))))

theorem scale_le (j : ℕ) : localScale j ≤ referenceRoot j :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem scale_ratio (hj : j ≤ 453) : referenceRoot j ≤ 5/4*localScale j := by
  have rp := root_positive j hj
  have a : 4*referenceRoot j ≤ 5*referenceRoot (j-1) := by
    cases j with
    | zero => rw [Nat.zero_sub]; linarith only [rp]
    | succ j => exact (Book.bounds (i:=j) (by omega)).2.1
  have b : 4*referenceRoot j ≤ 5*referenceRoot (min (j+1) 453) := by
    by_cases h : j < 453
    · rw [min_eq_left h]
      exact (Book.bounds h).1
    · rw [show min (j+1) 453 = j by omega]
      linarith only [rp]
  have u : 4/5*referenceRoot j ≤ localScale j :=
    le_min (by linarith only [(mesh_roots j hj).2])
      (le_min (by linarith only [rp]) (le_min (by linarith only [a]) (by linarith only [b])))
  linarith only [u]

theorem scale_window (hi : i ≤ 453)
    (window : (i ≤ j+1 ∧ j ≤ i+1) ∨ 250 ≤ referenceRoot i) :
    localScale j ≤ referenceRoot i := by
  rcases window with h|h
  · rcases lt_trichotomy i j with l|e|g
    · rw [show i = j-1 by omega]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [e]
      exact scale_le j
    · rw [show i = min (j+1) 453 by omega]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact (min_le_left _ _).trans h

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.scale_pos
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.scale_le
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.scale_ratio
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.scale_window
