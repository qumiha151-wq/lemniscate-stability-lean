import Migration.PackedTestFits

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def test (e : Error) (p : StatsPair) := Lane.ok e.w p && decide (Lane.total e.w p ≤ e.cap)

def accepts {n m : ℕ} (u : Piece n m) (e : Errors) :=
  space u &&
  test e.j (j (e.j.w+1) u) &&
  test e.d (d (e.d.w+1) u) &&
  test e.h (h (e.h.w+1) u) &&
  test e.z (z (e.z.w+1) u)

theorem test_eq (e : Error) (p : Pair) :
    test e (summaryPair (e.w+1) p) = e.accepts p := rfl

theorem sound {n m : ℕ} {u : Piece n m} {e : Errors} (a : accepts u e = true) :
    u.Checks e := by
  simp only [accepts,Bool.and_eq_true,←j_eq,←d_eq,←h_eq,←z_eq,test_eq] at a
  exact ⟨fits_all a.1.1.1.1,a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩

theorem complete {n m : ℕ} {u : Piece n m} {e : Errors} (a : space u = true)
    (b : u.Checks e) : accepts u e = true := by
  simp only [accepts,Bool.and_eq_true,←j_eq,←d_eq,←h_eq,←z_eq,test_eq]
  exact ⟨⟨⟨⟨a,b.j⟩,b.d⟩,b.h⟩,b.z⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.sound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.complete
