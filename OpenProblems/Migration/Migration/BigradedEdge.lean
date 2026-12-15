import Migration.BigradedFinite

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def endpoint (W m : ℕ) (c : ℤ) (p : Pair) :=
  pairAdd (pairScale 2 (place W m p)) (pairScale c (mode W m 1 p))

def affine (j : ℕ) := if j%2=0 then 0 else 1

theorem affine_eq (j : ℕ) (y : ℝ) :
    pathCheb (affine j) y = if j%2=0 then 1 else y := by
  unfold affine
  split <;> rfl

def onTail (W m j : ℕ) (p : Pair) :=
  pairScale 4 (pairAdd (mode W m (j+2) p) (pairNeg (mode W m (affine j) p)))

def onSlope (W m j : ℕ) (p : Pair) :=
  pairScale (-16) (pairAdd (pairScale ((j+2:ℕ):ℤ) (slopes W m p (j+2)))
    (pairNeg (pairScale ((affine j:ℕ):ℤ) (slopes W m p (affine j)))))

def rate (j : ℕ) (s : ℝ) :=
  -4*(((j+2:ℕ):ℝ)*second (1-2*s) (j+2) -
    ((affine j:ℕ):ℝ)*second (1-2*s) (affine j))

theorem tail_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (fun u => 2*pathWeight j (1-2*u)) (rate j s) s := by
  have d := ((hasDerivAt_id' s).const_mul (2:ℝ)).const_sub 1
  have t (l : ℕ) := (path_deriv (1-2*s) l).comp s d
  have v := ((t (j+2)).sub (t (affine j))).const_mul 2
  simp only [Function.comp_def,affine_eq] at v
  exact v.congr_deriv (by unfold rate;ring)

namespace Codes
variable {W d m j : ℕ} {t x s z : ℝ} {p : Pair} {k : ℤ}
    (u : Codes W t x k 0 d p (z:ℂ)) (h : Real.cos t = 1-2*s)
include u h

theorem edge (a : 1 ≤ m) (c : ℤ) : Codes W t x k m d (endpoint W m c p)
    ((((2:ℝ)+2*c*(1-2*s))*z:ℝ):ℂ) := by
  have r := ((u.delayed m).scale 2).plus ((u.cosine a).scale c)
  rw [h,pathCheb] at r
  convert r using 1 <;> try rfl
  push_cast
  ring

theorem tail (a : j+2 ≤ m) : Codes W t x k m d (onTail W m j p)
    (((8:ℝ)*pathWeight j (1-2*s)*z:ℝ):ℂ) := by
  have b : affine j ≤ m := by unfold affine;split <;> omega
  have r := ((u.cosine a).sub (u.cosine b)).scale 4
  rw [h,affine_eq] at r
  convert r using 1 <;> try rfl
  unfold pathWeight
  push_cast
  ring

theorem tail_rate (a : j+2 ≤ m) : Codes W t x k m d (onSlope W m j p)
    (((4:ℝ)*rate j s*z:ℝ):ℂ) := by
  have b : affine j ≤ m := by unfold affine;split <;> omega
  have r := (((u.slope a).scale ((j+2:ℕ):ℤ)).sub
    ((u.slope b).scale ((affine j:ℕ):ℤ))).scale (-16)
  rw [h] at r
  convert r using 1 <;> try rfl
  unfold rate
  push_cast
  ring

end Codes

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.tail_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.edge
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.tail
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Codes.tail_rate
