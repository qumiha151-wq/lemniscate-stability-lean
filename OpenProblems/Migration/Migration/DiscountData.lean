import Migration.DiscountTrace
import Migration.DiscountWeight

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel

abbrev path (F : ℕ → AngularPiece) := panels F 453 Seed.anchor
abbrev input (F : ℕ → AngularPiece) := right F 453 Seed.anchor

/-- The logarithmic length and center are reconstructed by exact
quadratures. Their values at seams are not additional parameters. -/
structure Reference (F : ℕ → AngularPiece) (k : ℕ → ℝ) (a : ℝ) : Prop where
  root : Seed.Root a
  start : (F 453).f (F 453).S = Seed.phi a
  join : ∀ i < 453, (F i).f (F i).S = (F (i+1)).f 0
  roots : ∀ i ≤ 453, 4 ≤ k i ∧ k i ≤ 263
  mesh : ∀ i ≤ 453, 1/160 ≤ (F i).S*(k i)^4 ∧ 1005/1000*(F i).S*(k i)^4 ≤ 1/4
  ratio : ∀ i < 453, 9/10*k i ≤ k (i+1) ∧ 9/10*k (i+1) ≤ k i
  radius : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, 15/2 ≤ (F i).radius (input F i) s ∧
    (F i).radius (input F i) s ≤ 15
  mirror : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, Square.MirrorCheck (k i) ((F i).f s)
  terminal : Target.Region (path F 0)

/-- Angular tests before the substitution of a polynomial. -/
structure Errors (F : ℕ → AngularPiece) (k : ℕ → ℝ) : Prop where
  rms : ∀ i ≤ 453, (F i).S * (∫ s in (0:ℝ)..(F i).S, (F i).defectSize s^2) ≤
    quota (path F) k i ^ 2
  peak : ∀ i ≤ 453, ∀ s ∈ Icc 0 (F i).S, (F i).S * (F i).defectSize s ≤
    195*quota (path F) k i

namespace Reference
variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ} (h : Reference F k a)
include h

theorem kp (i : ℕ) (hi : i ≤ 453) : 0 < k i := by linarith only [(h.roots i hi).1]

theorem cap : BillCap (path F) k := fun i hi => (h.mesh i hi).2

theorem qp (i : ℕ) (hi : i ≤ 453) : 0 < quota (path F) k i := by
  have pos : 0 < bill (path F) k i := by
    have u := h.kp i hi
    have v := (path F i).size
    unfold bill
    positivity
  exact mul_pos pos (credit_pos ..)

theorem joined (i : ℕ) (hi : i < 453) : (path F i).Joins (path F (i+1)) :=
  joins F 453 Seed.anchor hi (h.join i hi)

theorem initial_closed : centreDir (F 453).f (F 453).S = 0 := by
  rw [centreDir,h.start]
  exact h.root.mean_zero

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.kp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.qp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.joined
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.initial_closed
