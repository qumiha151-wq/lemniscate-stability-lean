import Migration.PackedTestTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (w W n m : ℕ)

def jetRow (j : ℕ) (a : Table) := row w n 1 (jet a j)

def angle (j : ℕ) (p : Arc) :=
  plusPair (plusPair (edge w W m (-1) (jetRow w n j p.l))
    (edge w W m 1 (jetRow w n j p.r)))
    (sum (fun i : Fin p.tail.length => extra w W m i.val (jetRow w n j (p.tail.get i))))

def speed (j : ℕ) (p : Arc) :=
  plusPair (scalePair 4 (delay w W m
    (plusPair (jetRow w n j p.l) (minusPair (jetRow w n j p.r)))))
    (sum (fun i : Fin p.tail.length => change w W m i.val (jetRow w n j (p.tail.get i))))

def lineData {m : ℕ} (f : Fin (m+1) → StatsPair) :=
  plusPair (delay w W m (f 0)) (sum (fun i : Fin m => wave w W m (i.val+1) (f i.succ)))

def even {m : ℕ} (a : FieldRows m) :=
  lineData w W (fun i => row w (n+1) 0 (a i))

def constant {m : ℕ} (a : Fin (m+1) → ℤ) := lineData w W (fun i => val (a i))

theorem angle_eq (j : ℕ) (p : Arc) :
    summaryPair w (rawCode W n m j p) = angle w W n m j p := by
  simp only [rawCode,angle,add,edge_eq,sum_eq,extra_eq,table,jetRow,row_eq]

theorem speed_eq (j : ℕ) (p : Arc) :
    summaryPair w (rateCode W n m j p) = speed w W n m j p := by
  simp only [rateCode,speed,add,scale,neg,delay_eq,sum_eq,change_eq,table,jetRow,row_eq]

theorem even_eq (a : FieldRows m) :
    summaryPair w (code W n a) = even w W n a := by
  simp only [code,column,even,lineData,add,delay_eq,sum_eq,wave_eq,row_eq]

theorem constant_eq (a : Fin (m+1) → ℤ) :
    summaryPair w (column W (numbers a)) = constant w W a := by
  simp only [numbers,column,constant,lineData,add,delay_eq,sum_eq,wave_eq,scalar]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.angle_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.speed_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.even_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.constant_eq
