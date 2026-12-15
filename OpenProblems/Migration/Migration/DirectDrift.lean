import Migration.DirectMirror

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- In the reflected class it suffices to check two suprema and one
integral. The latter uses the same rate as the radius equation. -/
structure MirrorCheck (k : ℝ) (f : ℝ → ℝ) : Prop extends BoxBound k f where
  smooth : ContDiff ℝ ∞ f
  reflect : Reflected f
  mass : stressMass f ≤ 50*k^3

namespace MirrorCheck
variable {k : ℝ} {f : ℝ → ℝ} (h : MirrorCheck k f) (kp : 0 < k)
include h kp

theorem matrix : Nonempty (Uniform k (fun x => iteratedDeriv 1 f x/k)) :=
  (h.toBoxBound.pointwise h.smooth h.reflect.periodic kp).uniform h.smooth h.reflect.periodic kp

theorem drift (x : ℝ) : |scalarU f x/k^3| ≤ 14 := by
  have ua := h.first x
  have tb := h.toBoxBound.second h.smooth h.reflect.periodic kp x
  have wt : |iteratedDeriv 1 f x*iteratedDeriv 2 f x| ≤ 6/5*k^3 := by
    rw [rootJet,abs_div,abs_of_pos (pow_pos kp 1),div_le_iff₀ (pow_pos kp 1)] at ua
    rw [rootJet,abs_div,abs_of_pos (pow_pos kp 2),div_le_iff₀ (pow_pos kp 2)] at tb
    rw [abs_mul]
    exact (mul_le_mul ua tb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3),scalarU,tangentRate]
  apply (abs_sub ..).trans
  linarith only [h.reflect.ramp h.smooth x, h.mass, wt, pow_pos kp 3]

end MirrorCheck

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.MirrorCheck.matrix
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.MirrorCheck.drift
