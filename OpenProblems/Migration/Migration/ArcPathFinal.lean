import Migration.ArcPathSlice

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Piece
variable {n m : ℕ} (u : Piece n m) (δ : ℝ) (r z : ℝ → ℝ)

/-- The remaining scalar conditions are one-variable tests on [0,1].
The formula uses the uncorrected sampled velocity V. -/
structure Scalar : Prop where
  rd : Differentiable ℝ r
  zd : Differentiable ℝ z
  band : ∀ s ∈ Icc 0 1, 38/5 ≤ r s ∧ r s ≤ 149/10
  size : ∀ s ∈ Icc 0 1, |deriv r s-u.S*(r s*u.M s)| ≤ 5/10^11
  phase : ∀ s ∈ Icc 0 1, |u.ang s 0| ≤ 3
  pos : ∀ s ∈ Icc 0 1, |deriv z s+u.S*(r s*u.V s)|+u.S*15*2^28*δ ≤ 6/10^7

variable {u δ r z} {c : ℝ}

theorem Scalar.height (p : u.Scalar δ r z) (g : u.Shift c δ) {s : ℝ} (h : s ∈ Icc 0 1) :
    |deriv z s+u.S*(r s*sampled (u.F c s) (u.P s))| ≤ 6/10^7 := by
  have v := g.lift h (p.phase s h)
  have a := p.band s h
  have t : |r s| ≤ 15 := abs_le.mpr ⟨by linarith only [a.1],by linarith only [a.2]⟩
  have l : |u.S*(r s*(sampled (u.F c s) (u.P s)-u.V s))| ≤ u.S*15*2^28*δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg u.sn]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul t v (abs_nonneg _) (by norm_num)) u.sn).trans
    exact le_of_eq (by ring)
  rw [show deriv z s+u.S*(r s*sampled (u.F c s) (u.P s)) =
    deriv z s+u.S*(r s*u.V s)+u.S*(r s*(sampled (u.F c s) (u.P s)-u.V s)) by ring]
  exact (abs_add_le ..).trans ((add_le_add le_rfl l).trans (p.pos s h))

def adjust (u : Piece n m) (f : ℝ → ℝ) (s : ℝ) := f (s/u.S)

theorem Control.check {e : Errors} {k ε : ℝ} (a : u.Control e c δ k ε)
    (p : u.Scalar δ r z) (g : u.Regular c) :
    Check (path g) k ε (u.adjust r) (u.adjust z) (u.record e δ) := by
  refine ⟨fun _ h => a.slice (normalized g.pos h), a.small,
    fun _ h x _ => a.test g h x,a.pay,fun s _ => ?_,fun _ h => p.band _ (normalized g.pos h),
    fun s h => ?_,fun s _ => ?_,fun s h => ?_,fun s h => ?_⟩
  · exact (p.rd _).comp s ((hasDerivAt_id' s).div_const u.S).differentiableAt
  · change u.S*|deriv (fun x => r (x/u.S)) s-r (s/u.S)*u.M (s/u.S)| ≤ _
    rw [sub_eq_add_neg,time_scale (f:=r) g.pos (p.rd _),mul_neg,←sub_eq_add_neg]
    exact p.size _ (normalized g.pos h)
  · exact (p.zd _).comp s ((hasDerivAt_id' s).div_const u.S).differentiableAt
  · change |u.F c (s/u.S) 0 + Real.pi/2| ≤ 3
    rw [u.at_zero]
    exact p.phase _ (normalized g.pos h)
  · change u.S*|deriv (fun x => z (x/u.S)) s +
      r (s/u.S)*sampled (u.F c (s/u.S)) (u.P (s/u.S))| ≤ _
    rw [time_scale (f:=z) g.pos (p.zd _)]
    exact p.height a.shift (normalized g.pos h)

end Piece

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Scalar.height
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Piece.Control.check
