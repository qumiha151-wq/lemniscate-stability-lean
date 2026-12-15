import Migration.CompactTestMask

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (w W n m : ℕ)

def jetRow (j : ℕ) (a : Table) := row w n 1 (jet a j)

def angle (j : ℕ) (p : Arc) :=
  plusPair (plusPair (Fast.edge w W m (-1) (jetRow w n j p.l))
    (Fast.edge w W m 1 (jetRow w n j p.r)))
    (Fast.sum (fun i : Fin p.tail.length => Fast.extra w W m i.val (jetRow w n j (p.tail.get i))))

def speed (j : ℕ) (p : Arc) :=
  plusPair (scalePair 4 (Fast.delay w W m
    (plusPair (jetRow w n j p.l) (minusPair (jetRow w n j p.r)))))
    (Fast.sum (fun i : Fin p.tail.length => change w W m i.val (jetRow w n j (p.tail.get i))))

def even {m : ℕ} (a : FieldRows m) :=
  Fast.lineData w W (fun i => row w (n+1) 0 (a i))

theorem angle_eq (j : ℕ) (p : Arc) : angle w W n m j p = Fast.angle w W n m j p := by
  simp only [angle,Fast.angle,jetRow,Fast.jetRow,row_eq]

theorem speed_eq (j : ℕ) (p : Arc) : speed w W n m j p = Fast.speed w W n m j p := by
  simp only [speed,Fast.speed,jetRow,Fast.jetRow,row_eq,change_eq]

theorem even_eq (a : FieldRows m) : even w W n a = Fast.even w W n a := by
  simp only [even,Fast.even,row_eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.angle_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.speed_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Compact.even_eq
