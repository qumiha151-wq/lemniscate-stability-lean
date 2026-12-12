import Migration.MomentLedger

/-! Contraction for the archive, with all thirteen moment bounds discharged. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PrimitiveBounds Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
set_option maxHeartbeats 1100000

theorem archive_moments (i : ℕ) : Moments (archivePath i) :=
  moments_of_table kernel_table i

theorem archive_change (i : ℕ) : changeTest i := changeTest_of_table kernel_table i

theorem solution_of_grid {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (grid : gridComparison) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (u : Set.Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_finite_comparisons D ab per start grid kernel_table

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archive_moments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archive_change
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_grid
