import Migration.Carrier.SmoothQuotients

/-! # Smooth extension of the quadratic coefficient through zero step size -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
variable {R : E → Scale} {e x : E → ℝ}
namespace Scale
variable (d : Smooth R y) (h : ContDiffAt ℝ ∞ e y)
  (v : (R y).value (e y) ≠ 0) (u : (R y).z ≠ 0)
include d h

include v

theorem Smooth.tailTerm (l : ContDiffAt ℝ ∞ x y) :
    ContDiffAt ℝ ∞ (fun w => (R w).tailTerm (e w) (x w)) y := by
  have a := realC (d.q h v)
  have b := imagC (d.q h v)
  have c := d.q₁ h v
  have j := k_smooth.contDiffAt.comp y l
  have z := j.add (h.mul b)
  exact (((((imagC (d.q₂ h v)).sub
    (((contDiffAt_const.mul h).mul a).mul (imagC c))).sub ((realC c).mul z)).add
    ((contDiffAt_const.mul (a.pow 2)).mul z)).add
      ((contDiffAt_const.mul j).mul (b.pow 2))).add ((h.mul (b.pow 3)).div_const _)

include u

theorem Smooth.remainder (l : ContDiffAt ℝ ∞ x y) :
    ContDiffAt ℝ ∞ (fun w => (R w).remainder (e w) (x w)) y :=
  (imagC ((bar (T_smooth.contDiffAt.comp y l)).mul (d.imbalance h v u))).add
    (d.tailTerm h v l)

theorem Smooth.coefficient (l : ContDiffAt ℝ ∞ x y) :
    ContDiffAt ℝ ∞ (fun w => (R w).coefficient (e w) (x w)) y :=
  (d.remainder h v u l).div ((((d.value h).norm ℝ v).pow 3).mul (d.z.norm ℝ u))
    (mul_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr v)) (norm_ne_zero_iff.mpr u))

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.coefficient
