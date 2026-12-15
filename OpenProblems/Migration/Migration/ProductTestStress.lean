import Migration.ProductTestSquare

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Piece
variable {n m : ℕ} (u : Piece n m)

def H :=
  minus (minus (minus (pairScale 2 (pad (stride n) 1 0 (prod (u.arc 2) (u.arc 2))))
    (prod u.bCode u.bCode))
    (pairScale 16 (pad (stride n) (2*n+2) 0 u.muCode)))
    (pairScale (2*(scaleA:ℤ)) (pad (stride n) (n+1) m u.dp))

def Z :=
  pairAdd (pairScale (4*((2:ℤ)^50)*scaleA) (pad (stride n) (n+1) m u.speed))
    (pairScale (u.d:ℤ) (minus (prod (u.arc 1)
        (minus (pairScale 4 u.pCode) (pairScale 5 u.db)))
      (pairScale (4*(scaleA:ℤ)) (pad (stride n) (n+1) m (u.arc 4)))))

def drift (s x : ℝ) := u.P s x - 5/4*deriv (u.B s) x
def rateError (s x : ℝ) := deriv (fun y => u.ang y x) s +
    u.S*(-u.q 4 s x+u.q 1 s x*u.drift s x)

namespace FitsAll
variable {u} (h : u.FitsAll)
include h

theorem stress_code : Cert (stride n) (4*n+4) (m+m) u.H (fun s x =>
    2*(scaleA:ℝ)^2*(u.q 2 s x^2-u.B s x^2/2-u.M s-deriv (u.P s) x)) := by
  have g := (((h.angle_code 2).mul (h.angle_code 2)).align 1 0
    (show 2*n+1+(2*n+1)+2*1=4*n+4 by omega) (Nat.add_zero _)).scale 2
  have b := (h.square.cert (stride n)).mul (h.square.cert (stride n))
  rw [show 2*n+2+(2*n+2) = 4*n+4 by omega] at b
  have v := ((numeral (stride n) u.μ).align (2*n+2) 0
    (show 0+2*(2*n+2)=4*n+4 by omega) (Nat.add_zero _)).scale 16
  have y := ((h.ramp.slope_cert (stride n)).align (n+1) m
    (show 2*n+2+2*(n+1) = 4*n+4 by omega) rfl).scale (2*(scaleA:ℤ))
  have e := ((g.diff b).diff v).diff y
  unfold H minus prod bCode dp muCode B P
  convert e using 1
  funext s x
  unfold M
  push_cast
  field_simp [scale_pos.ne']
  ring

theorem force_code : Cert (stride n) (4*n+3) (m+m) u.Z (fun s x =>
    4*(2:ℝ)^50*(scaleA:ℝ)^2*u.rateError s x) := by
  have t := (h.angle.speed_scaled (stride n)).align (n+1) m
    (show 2*n+1+2*(n+1)=4*n+3 by omega) rfl
  have f := ((h.ramp.cert (stride n)).scale 4).diff ((h.square.slope_cert (stride n)).scale 5)
  have q := (h.angle_code 1).mul f
  rw [show 2*n+1+(2*n+2)=4*n+3 by omega] at q
  have v := ((h.angle_code 4).align (n+1) m
    (show 2*n+1+2*(n+1)=4*n+3 by omega) rfl).scale (4*(scaleA:ℤ))
  have e := (t.scale (4*((2:ℤ)^50)*scaleA)).sum ((q.diff v).scale (u.d:ℤ))
  unfold Z minus prod speed pCode db
  convert e using 1
  funext s x
  unfold rateError S drift P B ang
  rw [scaleA]
  push_cast
  ring

end FitsAll
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.FitsAll.stress_code
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.FitsAll.force_code
