import Migration.DiscountMesh
import Migration.DiscountIntegral

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel
namespace Reference
variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ}
  (h : Reference F k a) (e : Errors F k) {i : ℕ} {s : ℝ}
include h

theorem comparison {j : ℕ} (hi : i ≤ 453) (hj : j ≤ 453) (hs : s ∈ Icc 0 (F i).S)
    {v : ℝ} (hv : v ∈ Icc 0 (F j).S) (le : (path F i).t s ≤ (path F j).t v)
    (gap : (path F j).t v-(path F i).t s ≤ 16^4 * HeatBudget.span (k i)) :
    9/10*k j ≤ k i := by
  have m : i ≤ j+1 := by
    by_contra z
    linarith only [h.skip hi hv hs (by omega),le,(F (j+1)).size]
  have n : j ≤ i+1 := by
    by_contra z
    exact (not_lt.mpr ((h.skip hj hs hv (by omega)).trans gap)) (h.spacing (by omega))
  rcases (show j=i ∨ j=i+1 ∨ i=j+1 by omega) with rfl|rfl|rfl
  · linarith only [h.kp j hj]
  · exact (h.ratio i hj).2
  · exact (h.ratio j hi).1

include e

theorem direct : MirrorPath (path F) k := by
  exact ⟨zero F 453 Seed.anchor,fun i _ => clocks F 453 Seed.anchor i,h.joined,
    h.roots,h.radius,fun _ hi _ hs => h.tiny e hi hs,h.mirror,
    fun _ hi _ hs _ hj _ hv le gap => h.comparison hi hj hs hv le gap,
    h.cap,fun _ hi _ hs => h.small_peak e hi hs,h.light e⟩

theorem target : ExactInitial.Packed.Target.Path (path F) k a :=
  ⟨h.direct e,scale F 453 Seed.anchor,h.start,base_point F 453 Seed.anchor,h.terminal⟩

theorem crossing : ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
    (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  (h.target e).crossing h.root

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.comparison
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.direct
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.target
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.crossing
