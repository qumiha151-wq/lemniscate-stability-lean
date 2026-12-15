import Migration.BandTestRead

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Polynomial

def D (W k : ℕ) (t x : ℝ) (n : ℕ) (a : ℤ) :=
  (a:ℂ)*(carrier 1 t)^(n/W)*((freq W k n:ℂ)*Complex.I*carrier (freq W k n) x)

theorem dweight (W k : ℕ) (t x : ℝ) (n : ℕ) (a : ℤ) :
    HasDerivAt (fun y => weight W k t y n a) (D W k t x n a) x :=
  (carrier_deriv _ _).const_mul _

theorem charge (W k : ℕ) (t x : ℝ) (n : ℕ) (a : ℤ) :
    ‖D W k t x n a‖ ≤ k*(a.natAbs:ℝ) := by
  simp only [D,norm_mul,norm_pow,carrier_unit,one_pow,Complex.norm_I,mul_one,
    Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap W k n) (abs_nonneg _)

def diff (W k : ℕ) (t x : ℝ) (p : Expr) :=
  ∑ i ∈ Finset.range (p.bounds.1+1), D W k t x i (p.poly.coeff i)

theorem diff_bound {w : ℕ} (W k : ℕ) (t x : ℝ) (p : Expr)
    (a : Lane.ready w (summary (w+1) p) = true) :
    ‖diff W k t x p‖ ≤ k*(Lane.charge w (summary (w+1) p):ℝ) := by
  rw [Lane.coeff_sum _ _ a,Nat.cast_sum,Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => charge W k t x i _)

theorem differentiates (W k : ℕ) (t x : ℝ) (p : Expr) :
    HasDerivAt (fun y => functional W k t y p.poly) (diff W k t x p) x := by
  have e (y : ℝ) : functional W k t y p.poly =
      ∑ i ∈ Finset.range (p.bounds.1+1), weight W k t y i (p.poly.coeff i) := by
    change p.poly.sum (weight W k t y) = _
    rw [sum_over_range' _ (by simp [weight]) _ (Nat.lt_succ_of_le p.bounded.degree_le)]
  simp_rw [e]
  exact HasDerivAt.fun_sum (fun i _ => dweight W k t x i _)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.dweight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.diff_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.differentiates
