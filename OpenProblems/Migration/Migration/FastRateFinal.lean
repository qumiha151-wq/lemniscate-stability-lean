import Migration.FastRateSweep

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def speed (w W n m j : ℕ) (p : Arc) :=
  plusPair (scalePair 4 (Fast.delay w W m (plusPair (Compact.jetRow w n j p.l)
    (minusPair (Compact.jetRow w n j p.r)))))
    (fast w W m (List.ofFn (fun i : Fin p.tail.length => Compact.jetRow w n j (p.tail.get i))))

theorem speed_eq (w W n m j : ℕ) (p : Arc) :
    speed w W n m j p = Compact.speed w W n m j p := by
  simp only [speed,fast_eq,direct_eq,zero_add,Compact.speed,Compact.change_eq]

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
      (even a W n (slopeRows u.b)) (speed a W n m 0 u.a))

theorem accepts_eq (u : Piece n m) (l : Band.Limits) (w : ℕ) :
    accepts u l w = FastTime.accepts u l w := by
  simp only [accepts,speed_eq,FastTime.accepts]

theorem sound {u : Piece n m} {l : Band.Limits} {w : ℕ} (ok : accepts u l w = true) :
    u.Checks (l.errors w n) :=
  FastTime.sound ((accepts_eq u l w).symm.trans ok)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.speed_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.accepts_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.Rate.sound
