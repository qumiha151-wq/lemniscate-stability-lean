import Migration.BudgetTestEnergy
import Migration.TestCapsFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

/-- The remaining inputs of one interval after the three products
have been checked. None of these inputs refer to another interval. -/
structure Data (p : Piece n m) where
  sides : Ceiling.Sides
  trace : Time.Sample p
  frame : Time.Frame

namespace Data
variable {p : Piece n m} (a : Data p) (e : Errors) (δ k ε : ℚ)

def accepts :=
  a.sides.accepts p δ k && basic p e δ k ε && energy p e δ k &&
    a.trace.test δ && a.frame.test a.trace δ

variable {a e δ k ε} {c : ℝ}

theorem control (g : p.Checks e) (h : a.accepts e δ k ε = true) (hc : |c| ≤ (δ:ℝ)) :
    p.Control e c (δ:ℝ) (k:ℝ) (ε:ℝ) := by
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨sh,v,t⟩ := Ceiling.Sides.spec g.fits h.1.1.1.1 hc
  obtain ⟨kp,f,y⟩ := basic_spec p e δ k h.1.1.1.2
  exact ⟨g,sh,kp,v,t,fun _ hs => mass p e δ k h.1.1.2 hc hs,f,y⟩

theorem complete (g : p.Checks e) (h : a.accepts e δ k ε = true) (hc : |c| ≤ (δ:ℝ))
    (hp : 0 < p.S) :
    ∃ r : p.Regular c, Check (Piece.path r) (k:ℝ) (ε:ℝ)
      (p.adjust (Time.read a.frame.r)) (p.adjust (Time.read a.frame.z)) (p.record e (δ:ℝ)) := by
  have b := control g h hc
  simp only [accepts,Bool.and_eq_true] at h
  have t := a.trace.good h.1.2
  have r := t.regular hp g.fits.angle.odd b.shift
  exact ⟨r,b.check (Time.Frame.scalar t h.2) r⟩

end Data

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.Data.control
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.Data.complete
