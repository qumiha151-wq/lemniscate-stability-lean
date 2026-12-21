import Migration.Carrier.Unweight

/-! # The weight difference is smooth across step zero even when the correction vanishes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}
variable {D : E → Scale}
namespace Scale
variable {y : E} (d : Smooth D y) (l : ContDiffAt ℝ ∞ e y)
    (u : (D y).z ≠ 0) (v : (D y).value (e y) ≠ 0)
include d l u v

theorem Smooth.gap : ContDiffAt ℝ ∞ (fun p => (D p).gap (e p)) y :=
  (((d.value l).add d.z).inner ℝ d.f).div
    (((d.value l).norm ℝ v).add (d.z.norm ℝ u))
      (add_pos (norm_pos_iff.mpr v) (norm_pos_iff.mpr u)).ne'

theorem Smooth.invGap : ContDiffAt ℝ ∞ (fun p => (D p).invGap (e p)) y := by
  have a := (d.value l).norm ℝ v
  have b := d.z.norm ℝ u
  exact ((d.gap l u v).mul (((a.pow 2).add (a.mul b)).add (b.pow 2))).neg.div
    ((a.pow 3).mul (b.pow 4)) (mul_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr v))
      (pow_ne_zero 4 (norm_ne_zero_iff.mpr u)))

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.gap
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.invGap
