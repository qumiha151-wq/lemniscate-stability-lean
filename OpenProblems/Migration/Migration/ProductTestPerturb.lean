import Migration.ProductTestBound

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem estimate_square {a b k δ : ℝ} (h : |b| ≤ k) (e : |a-b| ≤ δ) (d : δ ≤ 1) :
    |a^2-b^2| ≤ (2*k+1)*δ := by
  rw [sq_sub_sq,abs_mul]
  have y : |a+b| ≤ 2*k+1 := abs_le.mpr
    ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp h).1,d],
     by linarith only [(abs_le.mp e).2,(abs_le.mp h).2,d]⟩
  exact mul_le_mul y e (abs_nonneg _) ((abs_nonneg _).trans y)

theorem estimate_cross {a A b B δ : ℝ} (h : |a| ≤ 512)
    (g : |b| ≤ 2^20) (e : |A-a| ≤ δ) (f : |B-b| ≤ δ) (d : δ ≤ 1) :
    |A*B-a*b| ≤ 2^21*δ := by
  have y : |A| ≤ 513 := by
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp h).1,d],
      by linarith only [(abs_le.mp e).2,(abs_le.mp h).2,d]⟩)
  rw [show A*B-a*b=A*(B-b)+b*(A-a) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have p := (abs_nonneg _).trans e
  exact (add_le_add (mul_le_mul y f (abs_nonneg _) (by norm_num))
    (mul_le_mul g e (abs_nonneg _) (by norm_num))).trans (by linarith only [p])

theorem estimate_cube {a A δ : ℝ} (h : |a| ≤ 512)
    (e : |A-a| ≤ δ) (d : δ ≤ 1) :
    |A^3-a^3| ≤ 2^20*δ := by
  have y : |A| ≤ 513 := abs_le.mpr
    ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp h).1,d],
     by linarith only [(abs_le.mp e).2,(abs_le.mp h).2,d]⟩
  rw [show A^3-a^3=(A*A+a^2+A*a)*(A-a) by ring,abs_mul]
  refine mul_le_mul ?_ e (abs_nonneg _) (by norm_num)
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul,abs_mul,abs_pow]
  exact (add_le_add (add_le_add (mul_le_mul y y (abs_nonneg _) (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) h 2))
    (mul_le_mul y h (abs_nonneg _) (by norm_num))).trans (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.estimate_square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.estimate_cross
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.estimate_cube
