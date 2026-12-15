import Migration.ProductTestForcing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Piece
variable {n m : ℕ} (u : Piece n m) (e : Errors) (δ : ℝ)

/-- The corrected error constants are valid for every root in the
initial enclosure. On every later interval one sets δ to zero. -/
def residuals : Record where
  B := u.B
  P := u.P
  m := u.M
  j := e.square+2^11*δ
  d := e.slope+2^22*δ
  h := e.stress+2^22*δ
  z := e.force+(1+u.S*(1+2^36))*δ

namespace Checks
variable {u e δ} {c s : ℝ} (b : u.Checks e) (t : u.Shift c δ)
include b t

omit b in
theorem positive : 0 ≤ (u.residuals e δ).j ∧ 0 ≤ (u.residuals e δ).d ∧
    0 ≤ (u.residuals e δ).h ∧ 0 ≤ (u.residuals e δ).z := by
  have p := t.dn
  have q := u.sn
  obtain ⟨a,d,h,z⟩ := e.nonnegative
  simp only [residuals]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

variable (hs : s ∈ Icc 0 1)
include hs

theorem first (x : ℝ) : |iteratedDeriv 1 (u.F c s) x^2-u.B s x| ≤ (u.residuals e δ).j := by
  have q := t.one hs x
  have p := b.square hs x
  simp only [residuals]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp q).1,(abs_le.mp p).1],
    by linarith only [(abs_le.mp q).2,(abs_le.mp p).2]⟩

theorem second (x : ℝ) :
    |2*iteratedDeriv 1 (u.F c s) x*iteratedDeriv 2 (u.F c s) x-deriv (u.B s) x| ≤
    (u.residuals e δ).d := by
  have q := t.cross hs x
  have p := b.slope hs x
  simp only [residuals]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp q).1,(abs_le.mp p).1],
    by linarith only [(abs_le.mp q).2,(abs_le.mp p).2]⟩

theorem third (x : ℝ) :
    |iteratedDeriv 2 (u.F c s) x^2-u.B s x^2/2-u.M s-deriv (u.P s) x| ≤
    (u.residuals e δ).h := by
  have q := t.two hs x
  have p := b.stress hs x
  simp only [residuals]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp q).1,(abs_le.mp p).1],
    by linarith only [(abs_le.mp q).2,(abs_le.mp p).2]⟩

theorem fourth (x : ℝ) :
    |deriv (fun y => u.F c y x) s + u.S*trialRate (u.F c s) (u.B s) (u.P s) x| ≤
    (u.residuals e δ).z := by
  have q := t.forcing hs x
  have p := b.force hs x
  simp only [residuals]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp q).1,(abs_le.mp p).1],
    by linarith only [(abs_le.mp q).2,(abs_le.mp p).2]⟩

end Checks
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.positive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.first
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.second
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.third
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.fourth
