import Migration.SpinTestMotion
import Migration.SpinTestAnchor

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} (p : Piece n m) (δ : ℝ) (r z u v : ℝ → ℝ) (D : ℝ)

structure Inputs : Prop where
  rotation : Test (fun s => p.ang s 0) u v
  rd : Differentiable ℝ r
  zd : Differentiable ℝ z
  band : ∀ s ∈ Icc 0 1, 38/5 ≤ r s ∧ r s ≤ 149/10
  size : ∀ s ∈ Icc 0 1, |deriv r s-p.S*(r s*p.M s)| ≤ 5/10^11
  cap : ∀ s ∈ Icc 0 1, charge p s ≤ D
  pos : ∀ s ∈ Icc 0 1, |deriv z s+p.S*(r s*vertical p u v s)|+
    p.S*15*D*(1/10^9)+p.S*15*2^28*δ ≤ 6/10^7

variable {p δ r z u v D}

theorem Inputs.scalar (b : Inputs p δ r z u v D) : p.Scalar δ r z := by
  refine ⟨b.rd,b.zd,b.band,b.size,b.rotation.phase,fun s hs => ?_⟩
  exact (add_le_add (transfer (z:=deriv z s) b.rotation hs (b.band s hs) (b.cap s hs))
    le_rfl).trans (b.pos s hs)

theorem Inputs.check {c k ε : ℝ} {e : Errors} (b : Inputs p δ r z u v D)
    (a : p.Control e c δ k ε) (g : p.Regular c) :
    Check (Piece.path g) k ε (p.adjust r) (p.adjust z) (p.record e δ) :=
  a.check b.scalar g

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.Inputs.scalar
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.Inputs.check
