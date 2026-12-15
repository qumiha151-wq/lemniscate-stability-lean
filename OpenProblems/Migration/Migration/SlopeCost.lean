import Migration.HalfFinal
import Migration.ClockworkEstimate

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- At unit frequency the moving-origin term costs one amplitude.
The inhomogeneous fourth-order estimate costs only five eighths
of a power of physical age. -/
theorem jacobi_cost {r D R h : ℝ} (hr : 4 ≤ r) (hR : 7 ≤ R)
    (hd : 0 ≤ D) (hp : 0 < h) (small : r*h^2 ≤ 1/9) :
    (2 + period/2*r*2)*(r*2*(2/5*D)/R) +
      (2*(2/5*D)/h^5 + (r*2)^2*(2*(2/5*D)/h))/(R*r) ≤
      r^2*D + (3/25)*D/(r*h^5) := by
  have rp : 0 < r := by linarith
  have large : 0 < R := by linarith
  apply add_le_add
  · rw [← mul_div_assoc,div_le_iff₀ large]
    have per : period ≤ 7 := by
      unfold period
      linarith [Real.pi_lt_four,Real.pi_lt_d2]
    have le : (2 + period/2*r*2)*(4/5) ≤ r*R := by
      have a := mul_le_mul_of_nonneg_right per rp.le
      have b := mul_le_mul_of_nonneg_left hR rp.le
      linarith
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right le
      (show 0 ≤ r*D by positivity)).trans_eq (by ring))
  · have sq := pow_le_pow_left₀ (by positivity) small 2
    have le : (4/5)*(1 + 4*r^2*h^4) ≤ 3/25*R := by linarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_right le hd]

theorem past_cost {r D : ℝ} (hr : 4 ≤ r) (hd : 0 ≤ D) :
    3/25*D/(r*eighth (span r)^5) ≤ 15*r^2*D := by
  have rp : 0 < r := by linarith
  let h := eighth (span r)
  have hp : 0 < h := eighth_pos (span_pos rp)
  have eq : 1/(9*r) ≤ h^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← pow_mul,eighth_pow (span_pos rp).le]
    exact le_rfl
  have q : 1 ≤ 9*r*h^2 := by
    rw [mul_comm _ (h^2)]
    exact (div_le_iff₀ (by positivity)).mp eq
  have b : 1 ≤ (3/2)*r*h := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [q, mul_le_mul_of_nonneg_left hr (show 0 ≤ r*h^2 by positivity)]
  have c := mul_le_mul (pow_le_pow_left₀ zero_le_one q 2) b zero_le_one (sq_nonneg _)
  change 3/25*D/(r*h^5) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [hd, mul_le_mul_of_nonneg_right c hd]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.jacobi_cost
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.past_cost
