import Migration.PackedTestFields

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def sub (x y : StatsPair) := plusPair x (minusPair y)
def align (w W j k : ℕ) := shiftPair w (j+W*k)

def square (w W n m : ℕ) (v b : StatsPair) :=
  sub (timesPair v v) (scalePair scaleA (align w W n m b))

def slope (w W n m : ℕ) (v u db : StatsPair) :=
  sub (scalePair 2 (timesPair v u)) (scalePair scaleA (align w W n m db))

def stress (w W n m : ℕ) (u b c dp : StatsPair) :=
  sub (sub (sub (scalePair 2 (align w W 1 0 (timesPair u u)))
    (timesPair b b))
    (scalePair 16 (align w W (2*n+2) 0 c)))
    (scalePair (2*(scaleA:ℤ)) (align w W (n+1) m dp))

def forcing (w W n m d : ℕ) (v q p db t : StatsPair) :=
  plusPair (scalePair (4*((2:ℤ)^50)*scaleA) (align w W (n+1) m t))
    (scalePair (d:ℤ) (sub (timesPair v
        (sub (scalePair 4 p) (scalePair 5 db)))
      (scalePair (4*(scaleA:ℤ)) (align w W (n+1) m q))))

variable (w : ℕ) {n m : ℕ} (u : Piece n m)

def j := square w (stride n) n m (angle w (stride n) n m 1 u.a)
    (even w (stride n) n u.b)

def d := slope w (stride n) n m (angle w (stride n) n m 1 u.a)
    (angle w (stride n) n m 2 u.a) (even w (stride n) n (slopeRows u.b))

def h := stress w (stride n) n m (angle w (stride n) n m 2 u.a)
    (even w (stride n) n u.b) (constant w (stride n) u.μ)
    (even w (stride n) n (slopeRows u.p))

def z := forcing w (stride n) n m u.d (angle w (stride n) n m 1 u.a)
    (angle w (stride n) n m 4 u.a) (even w (stride n) n u.p)
    (even w (stride n) n (slopeRows u.b)) (speed w (stride n) n m 0 u.a)

open Piece

theorem j_eq : summaryPair w u.J = j w u := by
  simp only [J,minus,prod,pad,arc,bCode,add,mul,scale,shift,neg,angle_eq,even_eq,
    j,square,sub,align]

theorem d_eq : summaryPair w u.Jx = d w u := by
  simp only [Jx,minus,prod,pad,arc,db,add,mul,scale,shift,neg,angle_eq,even_eq,
    d,slope,sub,align]

theorem h_eq : summaryPair w u.H = h w u := by
  simp only [H,minus,prod,pad,arc,bCode,dp,muCode,add,mul,scale,shift,neg,
    angle_eq,even_eq,constant_eq,h,stress,sub,align]

theorem z_eq : summaryPair w u.Z = z w u := by
  simp only [Z,minus,prod,pad,arc,pCode,db,Piece.speed,add,mul,scale,shift,neg,
    angle_eq,even_eq,speed_eq,z,forcing,sub,align]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.j_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.d_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.h_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fast.z_eq
