import Migration.SlopeCredit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The split point is used in a pointwise inequality only. No counting
of the intervals intersected by the smoothing window is necessary. -/
theorem age_cost {r t v D : ℝ} (hr : 4 ≤ r) (hu : r ≤ 300)
    (tp : 0 < t) (lo : 3000 ≤ v) (hd : 0 ≤ D)
    (near : t ≤ 16^4 * span r → D ≤ r^4/10^12) :
    3/25*D/(r*eighth (effective r t)^5) ≤
      15*r^2*D + creditRate r t v/10^6 := by
  have rp : 0 < r := by linarith
  have hp : 0 < eighth (t/16^4) := eighth_pos (by positivity)
  rcases le_total (t/16^4) (span r) with short|long
  · rw [effective,min_eq_left short]
    have dd := near (by rw [mul_comm]; exact (div_le_iff₀ (by norm_num)).mp short)
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (div_le_div_of_nonneg_right (credit_lower rp hu tp short lo) (by positivity))
    field_simp
    linarith only [dd,mul_le_mul_of_nonneg_right hu (pow_nonneg rp.le 3),pow_pos rp 3]
  · rw [effective,min_eq_right long]
    apply (past_cost hr hd).trans
    have vp : 0 < v := by linarith
    dsimp [creditRate]
    exact le_add_of_nonneg_right (by positivity)

theorem orbit_cost {r t v D R : ℝ} (hr : 4 ≤ r) (hu : r ≤ 300)
    (hR : 7 ≤ R) (tp : 0 < t) (lo : 3000 ≤ v) (hd : 0 ≤ D)
    (near : t ≤ 16^4 * span r → D ≤ r^4/10^12) :
    let h := eighth (effective r t)
    (2 + period/2*r*2)*(r*2*(2/5*D)/R) +
      (2*(2/5*D)/h^5 + (r*2)^2*(2*(2/5*D)/h))/(R*r) ≤
      16*r^2*D + creditRate r t v/10^6 := by
  have rp : 0 < r := by linarith
  have hp := effective_pos rp tp
  have a := span_rate rp hp (min_le_right _ _)
  apply (jacobi_cost hr hR hd (eighth_pos hp) a).trans
  linarith only [age_cost hr hu tp lo hd near]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.age_cost
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_cost
