import SolitonClassification.Ray.RateIndices

/-! # A scale-invariant transfer bound for any admissible curvature zero count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem mesh_transfer {H B R : ℝ} (a : 0 < H) (b : 1 ≤ B) (e : H ≤ B*R^6) :
    H*mesh H ≤ B*R^4 := by
  have m := mesh_pos a
  have d := zero_lt_one.trans_le b
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  calc
    _ = H^2*(H*mesh H^3) := by ring
    _ = H^2 := by rw [mesh_eq a,mul_one]
    _ ≤ (B*R^6)^2 := pow_le_pow_left₀ a.le e _
    _ = B^2*R^12 := by ring
    _ ≤ B^3*R^12 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) (by positivity)
    _ = _ := by ring

theorem count_transfer {H B R T l C N M : ℝ} (h : 0 < H) (b : 1 ≤ B)
    (j : H ≤ B*R^6) (r : 1 ≤ R) (x : 0 ≤ l) (k : l ≤ T) (p : 0 ≤ C)
    (v : |N/H-M| ≤ C*(1/H+mesh H*(l-0))) :
    |N-M*H| ≤ C*(1+B*T)*R^4 := by
  have q := mesh_transfer h b j
  have a := mul_le_mul q k x (show 0 ≤ B*R^4 by have := zero_lt_one.trans_le b;positivity)
  have d : 1 + H*mesh H*l ≤ (1+B*T)*R^4 := by linarith only [a,one_le_pow₀ (n:=4) r]
  have y := mul_le_mul_of_nonneg_right v h.le
  rw [show |N/H-M| * H = |(N/H-M)*H| by rw [abs_mul,abs_of_pos h],
    sub_mul,div_mul_cancel₀ _ h.ne',sub_zero,mul_assoc C,add_mul,div_mul_cancel₀ _ h.ne'] at y
  exact y.trans (by linarith only [mul_le_mul_of_nonneg_left d p])

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.count_transfer
