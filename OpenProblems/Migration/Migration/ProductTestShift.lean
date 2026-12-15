import Migration.ProductTestPerturb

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

def F (c : ℝ) := u.a.angle c

structure Shift (c δ : ℝ) : Prop where
  close : |c| ≤ δ
  small : δ ≤ 1
  bounds : c=0 ∨ ∀ s ∈ Icc 0 1, ∀ x,
    |u.q 1 s x| ≤ 512 ∧ |u.q 2 s x| ≤ 2^20 ∧ |u.drift s x| ≤ 2^36

theorem at_zero (c s : ℝ) : u.F c s 0 + Real.pi/2 = u.ang s 0 := by
  simp [F,Arc.angle,ang]

theorem time (c s x : ℝ) : HasDerivAt (fun y => u.F c y x)
    (deriv (fun y => u.ang y x) s - c*Real.sin x) s := by
  have a : HasDerivAt (fun y => u.ang y x) (deriv (fun y => u.ang y x) s) s :=
    ((time_deriv u.a 0 s x).div_const (unit:ℝ)).differentiableAt.hasDerivAt
  simpa only [mul_one, F, Arc.angle, ang, Pi.sub_apply] using (a.sub (((hasDerivAt_id' s).const_mul c).mul_const (Real.sin x))).sub_const (Real.pi/2)

theorem sn : 0 ≤ u.S := by unfold S; positivity

namespace Shift
variable {u} {c δ s : ℝ} (b : u.Shift c δ)
include b

theorem dn : 0 ≤ δ := (abs_nonneg c).trans b.close

variable (hs : s ∈ Icc 0 1)
include hs

theorem diff {j : ℕ} (hj : 0 < j) (x : ℝ) :
    |iteratedDeriv j (u.F c s) x-u.q j s x| ≤ δ := by
  unfold q ang
  rw [Arc.row_eq]
  exact (u.a.corrected hj hs x).trans b.close

omit b hs in
theorem equal (z : c=0) {j : ℕ} (hj : 0 < j) (x : ℝ) :
    iteratedDeriv j (u.F c s) x = u.q j s x := by
  unfold q ang
  rw [Arc.row_eq,F,Arc.actual _ hj,Arc.changeJet,z,zero_mul,zero_mul,sub_zero]

theorem one (x : ℝ) :
    |iteratedDeriv 1 (u.F c s) x^2-u.q 1 s x^2| ≤ 2^11*δ := by
  rcases b.bounds with h|h
  · rw [equal (u:=u) (s:=s) h (by decide : 0<1) x,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) b.dn
  exact (estimate_square (h s hs x).1 (b.diff hs (by decide) x) b.small).trans
    (mul_le_mul_of_nonneg_right (by norm_num) b.dn)

theorem two (x : ℝ) :
    |iteratedDeriv 2 (u.F c s) x^2-u.q 2 s x^2| ≤ 2^22*δ := by
  rcases b.bounds with h|h
  · rw [equal (u:=u) (s:=s) h (by decide : 0<2) x,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) b.dn
  exact (estimate_square (h s hs x).2.1 (b.diff hs (by decide) x) b.small).trans
    (mul_le_mul_of_nonneg_right (by norm_num) b.dn)

theorem cross (x : ℝ) :
    |iteratedDeriv 1 (u.F c s) x*iteratedDeriv 2 (u.F c s) x-u.q 1 s x*u.q 2 s x| ≤ 2^21*δ := by
  rcases b.bounds with h|h
  · rw [equal (u:=u) (s:=s) h (by decide : 0<1) x,equal (u:=u) (s:=s) h (by decide : 0<2) x,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) b.dn
  exact estimate_cross (h s hs x).1 (h s hs x).2.1
    (b.diff hs (by decide) x) (b.diff hs (by decide) x) b.small

theorem cube (x : ℝ) :
    |iteratedDeriv 1 (u.F c s) x^3-u.q 1 s x^3| ≤ 2^20*δ := by
  rcases b.bounds with h|h
  · rw [equal (u:=u) (s:=s) h (by decide : 0<1) x,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) b.dn
  exact estimate_cube (h s hs x).1 (b.diff hs (by decide) x) b.small

end Shift
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.two
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.cross
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Shift.cube
