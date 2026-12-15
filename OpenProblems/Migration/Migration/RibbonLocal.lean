import Migration.RibbonForce

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- All auxiliary functions are evaluated in a single piece.
The first three constants bound the errors in the square, its
derivative, and the differentiated primitive. -/
structure Record where
  B : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  m : ℝ → ℝ
  j : ℝ
  d : ℝ
  h : ℝ
  z : ℝ

def Record.tol (b : Record) (k : ℝ) := tolerance k b.j b.h

structure Check (p : AngularPiece) (k ε : ℝ) (r z : ℝ → ℝ) (b : Record) : Prop where
  slice : ∀ s ∈ Icc 0 p.S, Slice (p.f s) (b.B s) (b.P s) k (b.m s) b.j b.d b.h
  small : p.S*b.tol k ≤ 1/10^12
  test : ∀ s ∈ Icc 0 p.S, ∀ x ∈ Icc 0 period,
    p.S * |deriv (fun t => p.f t x) s + trialRate (p.f s) (b.B s) (b.P s) x| ≤ b.z
  pay : b.z + p.S*k*(16*b.tol k + 5/4*b.d) ≤ ε
  rdiff : ∀ s ∈ Icc 0 p.S, DifferentiableAt ℝ r s
  band : ∀ s ∈ Icc 0 p.S, 38/5 ≤ r s ∧ r s ≤ 149/10
  size : ∀ s ∈ Icc 0 p.S, p.S * |deriv r s - r s * b.m s| ≤ 5/10^11
  zdiff : ∀ s ∈ Icc 0 p.S, DifferentiableAt ℝ z s
  phase : ∀ s ∈ Icc 0 p.S, |p.f s 0 + Real.pi/2| ≤ 3
  pos : ∀ s ∈ Icc 0 p.S, p.S*|deriv z s+r s*sampled (p.f s) (b.P s)| ≤ 6/10^7

namespace Check
variable {p : AngularPiece} {k ε : ℝ} {r z : ℝ → ℝ} {b : Record}
  (c : Check p k ε r z b) {s : ℝ} (hs : s ∈ Icc 0 p.S)
include c hs

theorem defect {x : ℝ} (hx : x ∈ Icc 0 period) : p.S * |p.defectAngle s x| ≤ ε := by
  let v := trialRate (p.f s) (b.B s) (b.P s) x
  let u := deriv (fun t => p.f t x) s
  have a : p.S * |u+v| ≤ b.z := c.test s hs x hx
  have e : |phaseRate (p.f s) x-v| ≤ k*(16*b.tol k+5/4*b.d) := (c.slice s hs).estimate hx
  rw [show p.defectAngle s x = u+v+(phaseRate (p.f s) x-v) by
    change u+phaseRate (p.f s) x = _;ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) p.size.le).trans
  linarith only [a,mul_le_mul_of_nonneg_left e p.size.le,c.pay]

theorem log_test : p.S * |deriv r s - r s * logRate (p.f s)| ≤ 1/10^10 := by
  have a := c.band s hs
  have t : |r s| ≤ 15 := abs_le.mpr ⟨by linarith only [a.1],by linarith only [a.2]⟩
  have e : |r s * (logRate (p.f s) - b.m s)| ≤ 15*b.tol k := by
    rw [abs_mul]
    exact mul_le_mul t (c.slice s hs).mean (abs_nonneg _) (by norm_num)
  rw [show deriv r s - r s * logRate (p.f s) =
    deriv r s - r s * b.m s - r s * (logRate (p.f s) - b.m s) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) p.size.le).trans
  linarith only [c.size s hs,mul_le_mul_of_nonneg_left e p.size.le,c.small]

theorem point_test : p.S * |deriv z s + r s * sampleRate (p.f s)| ≤ 7/10^7 := by
  let V := sampled (p.f s) (b.P s)
  have a := c.band s hs
  have t : |r s| ≤ 15 := abs_le.mpr ⟨by linarith only [a.1],by linarith only [a.2]⟩
  have e : |r s * (sampleRate (p.f s) - V)| ≤ 15*(32*b.tol k) := by
    rw [abs_mul]
    exact mul_le_mul t ((c.slice s hs).sample_error (c.phase s hs)) (abs_nonneg _) (by norm_num)
  have u : p.S*|deriv z s+r s*V| ≤ 6/10^7 := c.pos s hs
  rw [show deriv z s + r s * sampleRate (p.f s) =
    deriv z s + r s * V + r s * (sampleRate (p.f s) - V) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) p.size.le).trans
  linarith only [u,mul_le_mul_of_nonneg_left e p.size.le,c.small]

end Check

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Check.defect
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Check.log_test
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Check.point_test
