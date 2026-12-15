import Migration.ProductTestStress

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

structure Error where
  w : ℕ
  cap : ℕ

def Error.accepts (e : Error) (p : Pair) :=
  admissible e.w p && decide (score e.w p ≤ e.cap)

structure Errors where
  j : Error
  d : Error
  h : Error
  z : Error

namespace Errors
variable (e : Errors)
def square := (e.j.cap:ℝ)/(scaleA:ℝ)^2
def slope := (e.d.cap:ℝ)/(scaleA:ℝ)^2
def stress := (e.h.cap:ℝ)/(2*(scaleA:ℝ)^2)
def force := (e.z.cap:ℝ)/(4*2^50*(scaleA:ℝ)^2)

theorem nonnegative :
    0 ≤ e.square ∧ 0 ≤ e.slope ∧ 0 ≤ e.stress ∧ 0 ≤ e.force := by
  unfold square slope stress force
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

end Errors

theorem bound {n k l : ℕ} {p : Pair} {e : Error} {s : ℝ} {f : ℝ → ℝ → ℝ} {d : ℝ}
    (h : Cert (stride n) k l p (fun t x => d*f t x)) (hk : k < stride n)
    (h₁ : 0 < d) (h₂ : e.accepts p = true)
    (hs : s ∈ Icc 0 1) (x : ℝ) : |f s x| ≤ e.cap/d := by
  obtain ⟨s₁,s₂⟩ := Bool.and_eq_true_iff.mp h₂
  have v := h.uniform hk (w:=e.w) s₁ hs x
  rw [abs_mul,abs_of_pos h₁,mul_comm] at v
  exact (le_div_iff₀ h₁).mpr (v.trans (Nat.cast_le.mpr (of_decide_eq_true s₂)))

namespace Piece
variable {n m : ℕ} (u : Piece n m) (e : Errors)

structure Checks : Prop where
  fits : u.FitsAll
  j : e.j.accepts u.J = true
  d : e.d.accepts u.Jx = true
  h : e.h.accepts u.H = true
  z : e.z.accepts u.Z = true

namespace Checks
variable {u e} (h : u.Checks e) {s : ℝ} (hs : s ∈ Icc 0 1)
include h hs

theorem square (x : ℝ) : |u.q 1 s x^2-u.B s x| ≤ e.square :=
  bound (f:=fun s x => u.q 1 s x^2-u.B s x) h.fits.square_code
    (by unfold stride;omega) (pow_pos scale_pos 2) h.j hs x

theorem slope (x : ℝ) : |2*u.q 1 s x*u.q 2 s x-deriv (u.B s) x| ≤ e.slope :=
  bound (f:=fun s x => 2*u.q 1 s x*u.q 2 s x-deriv (u.B s) x) h.fits.slope_code
    (by unfold stride;omega) (pow_pos scale_pos 2) h.d hs x

theorem stress (x : ℝ) : |u.q 2 s x^2-u.B s x^2/2-u.M s-deriv (u.P s) x| ≤ e.stress :=
  bound (f:=fun s x => u.q 2 s x^2-u.B s x^2/2-u.M s-deriv (u.P s) x)
    h.fits.stress_code (by unfold stride;omega)
    (mul_pos (by norm_num) (pow_pos scale_pos 2)) h.h hs x

theorem force (x : ℝ) : |u.rateError s x| ≤ e.force :=
  bound (f:=u.rateError) h.fits.force_code (by unfold stride;omega)
    (mul_pos (by norm_num) (pow_pos scale_pos 2)) h.z hs x

end Checks
end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.slope
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.stress
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Checks.force
