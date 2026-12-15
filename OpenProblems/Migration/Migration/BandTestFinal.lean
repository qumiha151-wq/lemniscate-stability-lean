import Migration.BandTestProducts

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Fast

def sq (w W n m : ℕ) (v b : StatsPair) :=
  sub (diagonal v) (scalePair scaleA (align w W n m b))

def stress (w W n m : ℕ) (u b c dp : StatsPair) :=
  sub (sub (sub (scalePair 2 (align w W 1 0 (diagonal u)))
    (diagonal b))
    (scalePair 16 (align w W (2*n+2) 0 c)))
    (scalePair (2*(scaleA:ℤ)) (align w W (n+1) m dp))

def force (w W n m d : ℕ) (v q p db t : StatsPair) :=
  plusPair (scalePair (4*((2:ℤ)^50)*scaleA) (align w W (n+1) m t))
    (scalePair (d:ℤ) (sub (joint v
        (sub (scalePair 4 p) (scalePair 5 db)))
      (scalePair (4*(scaleA:ℤ)) (align w W (n+1) m q))))

variable {n m : ℕ}

def accepts (u : Piece n m) (l : Limits) (w : ℕ) :=
  let W := stride n
  let a := w+1
  let v := angle a W n m 1 u.a
  let b := even a W n u.b
  space u &&
    test ⟨w,l.j⟩ (sq a W n m v b) &&
    test ⟨w,l.h⟩ (stress a W n m (angle a W n m 2 u.a) b
      (constant a W u.μ) (even a W n (slopeRows u.p))) &&
    test ⟨w,l.z⟩ (force a W n m u.d v (angle a W n m 4 u.a) (even a W n u.p)
      (even a W n (slopeRows u.b)) (speed a W n m 0 u.a))

theorem sound {u : Piece n m} {l : Limits} {w : ℕ} (ok : accepts u l w = true) :
    u.Checks (l.errors w n) := by
  have js (a b : StatsPair) : sq (w+1) (stride n) n m a b =
      Fast.square (w+1) (stride n) n m a b := by rw [sq,diagonal_eq,Fast.square]
  have hs (a b c d : StatsPair) : stress (w+1) (stride n) n m a b c d =
      Fast.stress (w+1) (stride n) n m a b c d := by rw [stress,diagonal_eq,diagonal_eq,Fast.stress]
  have zs (a b c d e : StatsPair) : force (w+1) (stride n) n m u.d a b c d e =
      Fast.forcing (w+1) (stride n) n m u.d a b c d e := by rw [force,joint_eq,Fast.forcing]
  simp only [accepts,js,hs,zs,Bool.and_eq_true] at ok
  change ((space u = true ∧ test ⟨w,l.j⟩ (Fast.j (w+1) u) = true) ∧
    test ⟨w,l.h⟩ (Fast.h (w+1) u) = true) ∧ test ⟨w,l.z⟩ (Fast.z (w+1) u) = true at ok
  rw [←j_eq,←h_eq,←z_eq] at ok
  exact sufficient (fits_all ok.1.1.1) ok.1.1.2 ok.1.2 ok.2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.sound
