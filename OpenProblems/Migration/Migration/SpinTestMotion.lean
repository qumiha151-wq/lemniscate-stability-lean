import Migration.SpinTestBound

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

def vertical (p : Piece n m) (u v : ℝ → ℝ) (s : ℝ) :=
    -(p.q 3 s 0 + p.q 1 s 0^3/2)*v s - (p.P s 0 - p.q 1 s 0*p.q 2 s 0)*u s

def charge (p : Piece n m) (s : ℝ) :=
    |p.q 3 s 0|+|p.q 1 s 0|^3/2+|p.P s 0|+|p.q 1 s 0| * |p.q 2 s 0|

theorem corrected {p : Piece n m} {u v : ℝ → ℝ} {s : ℝ}
    (h : Test (fun t => p.ang t 0) u v) (hs : s ∈ Icc 0 1) :
    |p.V s-vertical p u v s| ≤ charge p s*(1/10^9) := by
  obtain ⟨a,b⟩ := h.factors hs
  rw [show p.V s-vertical p u v s =
    (p.q 3 s 0+p.q 1 s 0^3/2)*(v s-(turns (p.ang s 0)).im) +
      (p.P s 0-p.q 1 s 0*p.q 2 s 0)*(u s-(turns (p.ang s 0)).re) by
      unfold Piece.V vertical;ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have f := mul_le_mul (abs_add_le (p.q 3 s 0) (p.q 1 s 0^3/2)) b
    (abs_nonneg _) (by positivity)
  have g := mul_le_mul (abs_sub (p.P s 0) (p.q 1 s 0*p.q 2 s 0)) a
    (abs_nonneg _) (by positivity)
  apply (add_le_add f g).trans
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),charge]
  exact le_of_eq (by ring)

theorem transfer {p : Piece n m} {u v : ℝ → ℝ} {s r z D : ℝ}
    (h : Test (fun t => p.ang t 0) u v) (hs : s ∈ Icc 0 1)
    (hr : 38/5 ≤ r ∧ r ≤ 149/10) (cap : charge p s ≤ D) :
    |z+p.S*(r*p.V s)| ≤ |z+p.S*(r*vertical p u v s)|+p.S*15*D*(1/10^9) := by
  have w : |r| ≤ 15 := abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have d := (corrected h hs).trans (mul_le_mul_of_nonneg_right cap (by norm_num))
  rw [show z+p.S*(r*p.V s) = z+p.S*(r*vertical p u v s)+
    p.S*r*(p.V s-vertical p u v s) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg p.sn,mul_assoc p.S 15 D]
  have a := mul_le_mul (mul_le_mul_of_nonneg_left w p.sn) d (abs_nonneg _) (by
    exact mul_nonneg p.sn (by norm_num))
  linarith only [a]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.corrected
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.transfer
