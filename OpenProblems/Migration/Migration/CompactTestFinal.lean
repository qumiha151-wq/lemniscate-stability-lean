import Migration.CompactTestFields

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

def accepts (u : Piece n m) (l : Band.Limits) (w : ℕ) :=
  let W := stride n
  let a := w+1
  let v := angle a W n m 1 u.a
  let b := even a W n u.b
  Fast.space u &&
    test ⟨w,l.j⟩ (Band.sq a W n m v b) &&
    test ⟨w,l.h⟩ (Band.stress a W n m (angle a W n m 2 u.a) b
      (Fast.constant a W u.μ) (even a W n (slopeRows u.p))) &&
    test ⟨w,l.z⟩ (Band.force a W n m u.d v (angle a W n m 4 u.a) (even a W n u.p)
      (even a W n (slopeRows u.b)) (speed a W n m 0 u.a))

theorem accepts_eq (u : Piece n m) (l : Band.Limits) (w : ℕ) :
    accepts u l w = Band.accepts u l w := by
  simp only [accepts,angle_eq,even_eq,speed_eq,test_eq,Band.accepts]

theorem sound {u : Piece n m} {l : Band.Limits} {w : ℕ} (ok : accepts u l w = true) :
    u.Checks (l.errors w n) :=
  Band.sound ((accepts_eq u l w).symm.trans ok)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.accepts_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.sound
