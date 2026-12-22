import Migration.Carrier.Macro.TwoSquares

/-! # Control both components without a sign condition on the second derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {b r s c d L M T : ℝ}

theorem complex_lower (p : 0 ≤ b) (q : b*c=1) (v : s^2=1) (u w y : ℂ) :
    -b*‖error s c w y‖^2-b*(L^2/4+s*L*r)*‖u‖^2 ≤
      2*(s*dot w y+s*r*dot w u+r*b*dot u y+r^2*b*‖u‖^2)+L*dot u w := by
  simp only [error,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,dot]
  linarith only [square_lower b r s L c u.re w.re y.re p q v,
    square_lower b r s L c u.im w.im y.im p q v]

theorem weight_lower (p : 0 ≤ b) (m : 0 ≤ M) (l : 0 ≤ L)
    (e : 1 ≤ r) (v : s^2=1) (d0 : -T*b ≤ d) :
    b*(1+M)+b*(L^2/4+s*L*r) ≤ growth M T L*r*b+r*d := by
  have y : s ≤ 1 := by nlinarith [sq_nonneg (s-1)]
  unfold growth
  have rr := zero_le_one.trans e
  linarith only [mul_le_mul_of_nonneg_left d0 rr,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right y l) rr) p,
    mul_le_mul_of_nonneg_right e (mul_nonneg (show 0 ≤ 1+M+L^2 by positivity) p),
    mul_nonneg (sq_nonneg L) p]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.complex_lower
#print axioms MigrationGeometry.Carrier.Macro.weight_lower
