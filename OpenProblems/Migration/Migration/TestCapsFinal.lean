import Migration.TestCapsFirst

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Endpoint square factors for the first and third derivatives. -/
structure Sides where
  left : Factor
  right : Factor
  left3 : Factor
  right3 : Factor

namespace Sides
variable {m n : ℕ} (u : Piece n m) (v : Sides) (δ k : ℚ)

def accepts :=
  test u.a v.left v.right 1 δ k &&
  test u.a v.left3 v.right3 3 δ (27/40*k^3) &&
    decide (δ ≤ 1) && (decide (δ = 0) || first u 383)

variable {u v δ k} {c : ℝ}

theorem spec (h : u.FitsAll) (a : v.accepts u δ k = true) (hc : |c| ≤ (δ:ℝ)) :
    u.Shift c (δ:ℝ) ∧
    (∀ s ∈ Icc 0 1, ∀ x, |iteratedDeriv 1 (u.F c s) x| ≤ (k:ℝ)) ∧
    ∀ s ∈ Icc 0 1, ∀ x, |iteratedDeriv 3 (u.F c s) x| ≤ 27/40*(k:ℝ)^3 := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a
  refine ⟨shift u h hc a.1.2 a.2,fun _ hs x =>
    sound (by decide) a.1.1.1 h.angle.odd hc hs x,fun _ hs x => ?_⟩
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Piece.F] using
    sound (by decide) a.1.1.2 h.angle.odd hc hs x
end Sides

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.Sides.spec
