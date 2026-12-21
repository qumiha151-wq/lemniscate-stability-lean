import Migration.Carrier.SmoothScale

/-! # The only denominators are the two nonzero physical tangent factors -/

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

theorem Smooth.weightStep : ContDiffAt ℝ ∞ (fun w => (R w).weightStep (e w)) y :=
  (d.f.mul ((bar (d.value h)).pow 2)).add
    ((d.z.mul (bar d.f)).mul ((bar (d.value h)).add (bar d.z)))

include v

theorem Smooth.q₁ : ContDiffAt ℝ ∞ (fun w => (R w).q₁ (e w)) y :=
  (divC d.b (d.value h) v).sub ((d.q h v).pow 2)

theorem Smooth.q₂ : ContDiffAt ℝ ∞ (fun w => (R w).q₂ (e w)) y :=
  ((divC d.c (d.value h) v).sub (((contDiffAt_const.mul (castC h)).mul
    (d.q h v)).mul (divC d.b (d.value h) v))).add
      ((contDiffAt_const.mul (castC h)).mul ((d.q h v).pow 3))

include u

theorem Smooth.slopeStep : ContDiffAt ℝ ∞ (fun w => (R w).slopeStep (e w)) y :=
  divC (d.g.sub (((castC h).mul d.f).mul (divC d.a d.z u))) (d.value h) v

theorem Smooth.imbalance : ContDiffAt ℝ ∞ (fun w => (R w).imbalance (e w)) y :=
  ((((d.value h).mul ((bar (d.value h)).pow 2)).mul d.W).add
    (((castC h).mul (d.weightStep h)).mul d.V)).sub
      (contDiffAt_const.mul (bar (d.slopeStep h v u)))

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.q₂
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.imbalance
