import Migration.FastTimeTree

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Compact
variable (w W n m : ℕ)

def angle (j : ℕ) (p : Arc) :=
  plusPair (plusPair (Fast.edge w W m (-1) (jetRow w n j p.l))
    (Fast.edge w W m 1 (jetRow w n j p.r)))
    (sum w (fun i : Fin p.tail.length => Pieces.extra w W m i.val (jetRow w n j (p.tail.get i))))

def lineData {r : ℕ} (f : Fin (r+1) → StatsPair) :=
  plusPair (Fast.delay w W r (f 0))
    (sum w (fun i : Fin r => Pieces.wave W r (i.val+1) (f i.succ)))

def even {r : ℕ} (a : FieldRows r) :=
  lineData w W (fun i => row w (n+1) 0 (a i))

def constant {r : ℕ} (a : Fin (r+1) → ℤ) := lineData w W (fun i => Fast.val (a i))

theorem angle_eq (j : ℕ) (p : Arc) : angle w W n m j p = Compact.angle w W n m j p := by
  simp only [angle,sum_eq,Pieces.extra_value,Compact.angle]

theorem even_eq (a : FieldRows m) : even w W n a = Compact.even w W n a := by
  simp only [even,lineData,sum_eq,Pieces.wave_value,Compact.even,Fast.lineData]

theorem constant_eq (a : Fin (m+1) → ℤ) : constant w W a = Fast.constant w W a := by
  simp only [constant,lineData,sum_eq,Pieces.wave_value,Fast.constant,Fast.lineData]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.angle_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.even_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.constant_eq
