import Migration.ClockworkTransfer

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

/-- Norm estimate for the rate of scaled curvature in a coordinate
moving by a single translation of the parameter circle. -/
theorem moving_cost {k R d K Z A W J V B M F H : ℝ}
    (kp : 0 < k) (rp : 0 < R) (mp : 0 ≤ M)
    (v : |R/k*K| ≤ V) (w : |(R/k)^2*J| ≤ B)
    (b : d^2 + (2*W/period)^2 ≤ (k*V*M)^2)
    (z : |Z| ≤ F) (a : |R^2*A| ≤ H) :
    |d/k*K + R/k*(A + K^2*Z + W*J)| ≤
      (V + period/2*k*B)*(k*V*M/R) + (H + (k*V)^2*F)/(R*k) := by
  have vp := (abs_nonneg _).trans v
  have bp := (abs_nonneg _).trans w
  have hp := period_pos
  have hd : |d| ≤ k*V*M :=
    abs_le_of_sq_le_sq (by linarith only [b,sq_nonneg (2*W/period)]) (by positivity)
  have hw : |W| ≤ period/2*(k*V*M) := by
    have l : |2*W/period| ≤ k*V*M :=
      abs_le_of_sq_le_sq (by linarith only [b,sq_nonneg d]) (by positivity)
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
    linarith only [(div_le_iff₀ hp).mp l]
  have vs := mul_le_mul_of_nonneg_left v kp.le
  have v2 : |R*K| ≤ k*V := by
    rw [show R*K = k*(R/k*K) by field_simp, abs_mul,abs_of_pos kp]
    exact vs
  have w2 : |R^2*J| ≤ k^2*B := by
    rw [show R^2*J = k^2*((R/k)^2*J) by field_simp,abs_mul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left w (sq_nonneg _)
  have bound : |d*(R*K) + (R^2*A + (R*K)^2*Z + W*(R^2*J))| ≤
      k*V*M*(k*V) + (H + (k*V)^2*F + period/2*(k*V*M)*(k^2*B)) := by
    apply (abs_add_le ..).trans
    refine add_le_add ?_ ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add a ?_)) ?_))
    · rw [abs_mul]
      exact mul_le_mul hd v2 (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) v2 2) z (abs_nonneg _) (sq_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul hw w2 (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos rp kp)
  rw [← abs_of_pos (mul_pos rp kp), ← abs_mul,
    show R*k*(d/k*K + R/k*(A+K^2*Z+W*J)) =
      d*(R*K) + (R^2*A + (R*K)^2*Z + W*(R^2*J)) by field_simp,
    abs_of_pos (mul_pos rp kp)]
  exact bound.trans_eq (by field_simp; ring)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.moving_cost
