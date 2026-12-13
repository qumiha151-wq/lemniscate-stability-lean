import Migration.LocalWords

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


open AngularPiece

def poly4 (a b c d : ℝ) : Series :=
  [(0,0,a),(1,0,b),(2,0,c),(3,0,d)]

theorem eval4 (a b c d y x : ℝ) :
    val (poly4 a b c d) y x = ((a+b*y+c*y^2+d*y^3:ℝ):ℂ) := by
  simp [val,poly4,direction]
  ring

def shapeB (v : Cubic) : Series :=
  let a := (v.a:ℝ)/8000000000000
  let b := (v.b:ℝ)/8000000000000
  let c := (v.c:ℝ)/8000000000000
  let d := (v.d:ℝ)/8000000000000
  poly4 (a+3*b+3*c+d) (-3*a-3*b+3*c+3*d) (3*a-3*b-3*c+3*d) (-a+3*b-3*c+d)

def slopeB (v : Cubic) : Series :=
  let a := (v.a:ℝ)/8000000000000
  let b := (v.b:ℝ)/8000000000000
  let c := (v.c:ℝ)/8000000000000
  let d := (v.d:ℝ)/8000000000000
  poly4 (2*(-3*a-3*b+3*c+3*d)) (4*(3*a-3*b-3*c+3*d)) (6*(-a+3*b-3*c+d)) 0

theorem val_shapeB (v : Cubic) (y x : ℝ) :
    val (shapeB v) y x = (v.eval ((1+y)/2):ℂ) := by
  unfold shapeB
  rw [eval4]
  congr 1
  unfold Cubic.eval
  ring

theorem val_slopeB (v : Cubic) (y x : ℝ) :
    val (slopeB v) y x = (v.slope ((1+y)/2):ℂ) := by
  unfold slopeB
  rw [eval4]
  congr 1
  unfold Cubic.slope
  ring

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.eval4
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_shapeB
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_slopeB
