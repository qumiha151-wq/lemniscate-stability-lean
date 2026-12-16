import Migration.BudgetTestErrors
import Migration.RowEnergyFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} (p : Piece n m) (e : Errors) (δ k : ℚ)

def norm := (Mass.budget p.a 2:ℚ)/unit + δ

def energy := Mass.accepts p.a 2 &&
  decide (7*max 0 (2*(norm p δ)^2-lower p+tol e δ k) ≤ 50*k^3)

theorem mass {c s : ℝ} (b : energy p e δ k = true) (hc : |c| ≤ (δ:ℝ))
    (hs : s ∈ Icc 0 1) :
    2*jetEn 2 (p.F c s) - period*p.M s +
    period*(p.residuals e (δ:ℝ)).tol k ≤ 50*(k:ℝ)^3 := by
  simp only [energy,Bool.and_eq_true,decide_eq_true_eq] at b
  have u : jetEn 2 (p.F c s) ≤ period*(norm p δ:ℝ)^2 := by
    simp only [norm,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Piece.F]
    exact Mass.energy p.a (by decide) b.1 hs hc
  let Y : ℝ := 2*(norm p δ:ℝ)^2 - (lower p:ℝ) + (tol e δ k:ℝ)
  have v : 7*max 0 Y ≤ 50*(k:ℝ)^3 := by
    have w := (Rat.cast_le (K:=ℝ)).mpr b.2
    push_cast at w
    exact w
  have a : period ≤ 7 := by unfold period;linarith only [Real.pi_lt_d4]
  have z := mul_le_mul_of_nonneg_left (lower_bound p hs) period_pos.le
  refine le_trans (b:=period*Y) ?_ ((mul_le_mul_of_nonneg_left
    (le_max_right 0 Y) period_pos.le).trans ((mul_le_mul_of_nonneg_right a
      (le_max_left 0 Y)).trans v))
  unfold Y
  rw [tol_eq p]
  linarith only [u,z]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.mass
