import Migration.FastTimeFields

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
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
    Compact.test ⟨w,l.j⟩ (Band.sq a W n m v b) &&
    Compact.test ⟨w,l.h⟩ (Band.stress a W n m (angle a W n m 2 u.a) b
      (constant a W u.μ) (even a W n (slopeRows u.p))) &&
    Compact.test ⟨w,l.z⟩ (Band.force a W n m u.d v (angle a W n m 4 u.a) (even a W n u.p)
      (even a W n (slopeRows u.b)) (Compact.speed a W n m 0 u.a))

theorem accepts_eq (u : Piece n m) (l : Band.Limits) (w : ℕ) :
    accepts u l w = Compact.accepts u l w := by
  simp only [accepts,angle_eq,even_eq,constant_eq,Compact.accepts]

theorem sound {u : Piece n m} {l : Band.Limits} {w : ℕ} (ok : accepts u l w = true) :
    u.Checks (l.errors w n) :=
  Compact.sound ((accepts_eq u l w).symm.trans ok)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.accepts_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.sound
