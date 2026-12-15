import Migration.ProductTestMean

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A single rectangle of angle, square, primitive and mean data.
Time runs from s=1 to s=0 in these normalized coordinates. -/
structure Piece (n m : ℕ) where
  a : Arc
  b : FieldRows m
  p : FieldRows m
  μ : Fin (m+m+1) → ℤ
  d : ℕ

def stride (n : ℕ) := 4*n+5

def minus (a b : Pair) := pairAdd a (pairNeg b)
def prod (a b : Pair) := pairMul a b

namespace Piece
variable {n m : ℕ} (u : Piece n m)

structure FitsAll : Prop where
  angle : Room u.a n m
  square : Fits u.b n
  ramp : Fits u.p n
  zero : ∀ j, (Support.moment true 0 (u.p j)).1 = 0

def arc (j : ℕ) := rawCode (stride n) n m j u.a
def speed := rateCode (stride n) n m 0 u.a
def bCode := code (stride n) n u.b
def pCode := code (stride n) n u.p
def db := code (stride n) n (slopeRows u.b)
def dp := code (stride n) n (slopeRows u.p)
def muCode := column (stride n) (numbers u.μ)

def ang := u.a.pure
def B := field u.b
def P := field u.p
def M (s : ℝ) := 8*data u.μ s / (scaleA:ℝ)^2
def S := (u.d:ℝ)/2^50

def q (j : ℕ) (s x : ℝ) := iteratedDeriv j (u.ang s) x

def J := minus (prod (u.arc 1) (u.arc 1))
  (pairScale scaleA (pad (stride n) n m u.bCode))

def Jx := minus (pairScale 2 (prod (u.arc 1) (u.arc 2)))
  (pairScale scaleA (pad (stride n) n m u.db))

namespace FitsAll
variable {u} (h : u.FitsAll)
include h

theorem primitive (s : ℝ) : Trial (u.P s) := trial h.zero s

theorem angle_code (j : ℕ) :
    Cert (stride n) (2*n+1) m (u.arc j) (fun s x => (scaleA:ℝ)*u.q j s x) := by
  simp only [q,ang,scaleA,Nat.cast_mul,Nat.cast_ofNat,arc]
  exact h.angle.spatial_scaled (stride n) j

theorem square_code : Cert (stride n) (4*n+2) (m+m) u.J
    (fun s x => (scaleA:ℝ)^2*(u.q 1 s x^2-u.B s x)) := by
  have a := (h.angle_code 1).mul (h.angle_code 1)
  rw [show 2*n+1+(2*n+1)=4*n+2 by omega] at a
  have b := ((h.square.cert (stride n)).align n m
    (show 2*n+2+2*n=4*n+2 by omega) rfl).scale (scaleA:ℤ)
  have y := a.diff b
  unfold J minus prod bCode B
  convert y using 1
  funext s x
  push_cast
  ring

theorem slope_code : Cert (stride n) (4*n+2) (m+m) u.Jx
    (fun s x => (scaleA:ℝ)^2*(2*u.q 1 s x*u.q 2 s x-deriv (u.B s) x)) := by
  have a := ((h.angle_code 1).mul (h.angle_code 2)).scale 2
  rw [show 2*n+1+(2*n+1)=4*n+2 by omega] at a
  have b := ((h.square.slope_cert (stride n)).align n m
    (show 2*n+2+2*n=4*n+2 by omega) rfl).scale (scaleA:ℤ)
  have y := a.diff b
  unfold Jx minus prod db B
  convert y using 1
  funext s x
  push_cast
  ring

end FitsAll
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.FitsAll.square_code
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.FitsAll.slope_code
