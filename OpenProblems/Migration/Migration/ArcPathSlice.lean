import Migration.ArcPathNormalize

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Piece
variable {n m : ℕ} (u : Piece n m) (e : Errors) (c δ k ε : ℝ)

def record : Record :=
  {u.residuals e δ with
    B := fun s => u.B (s/u.S)
    P := fun s => u.P (s/u.S)
    m := fun s => u.M (s/u.S)}

structure Control : Prop where
  checks : u.Checks e
  shift : u.Shift c δ
  kp : 0 < k
  first : ∀ s ∈ Icc 0 1, ∀ x, |iteratedDeriv 1 (u.F c s) x| ≤ k
  third : ∀ s ∈ Icc 0 1, ∀ x, |iteratedDeriv 3 (u.F c s) x| ≤ 27/40*k^3
  mass : ∀ s ∈ Icc 0 1, 2*jetEn 2 (u.F c s) - period*u.M s +
    period*(u.residuals e δ).tol k ≤ 50*k^3
  small : u.S*(u.residuals e δ).tol k ≤ 1/10^12
  pay : (u.residuals e δ).z + u.S*k*(16*(u.residuals e δ).tol k +
    5/4*(u.residuals e δ).d) ≤ ε

namespace Control
variable {u e c δ k ε} (a : u.Control e c δ k ε)
include a

theorem slice {s : ℝ} (h : s ∈ Icc 0 1) :
    Slice (u.F c s) (u.B s) (u.P s) k (u.M s)
      (u.residuals e δ).j (u.residuals e δ).d (u.residuals e δ).h := by
  have q := a.checks
  have p := Checks.positive (e:=e) a.shift
  refine ⟨(u.smooth c).comp (contDiff_const.prodMk contDiff_id),
    u.mirror q.fits.angle.odd c s,a.kp,q.fits.primitive s,p.1,p.2.1,p.2.2.1,
    a.first s h,a.third s h,fun x _ => q.first a.shift h x,
    fun x _ => q.second a.shift h x,fun x _ => q.third a.shift h x,a.mass s h⟩

theorem test (g : u.Regular c) {s : ℝ} (hs : s ∈ Icc 0 (path g).S) (x : ℝ) :
    (path g).S * |deriv (fun t => (path g).f t x) s +
      trialRate ((path g).f s) ((u.record e δ).B s) ((u.record e δ).P s) x| ≤
      (u.record e δ).z := by
  rw [scale g]
  exact a.checks.fourth a.shift (normalized g.pos hs) x

end Control
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Control.slice
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Control.test
