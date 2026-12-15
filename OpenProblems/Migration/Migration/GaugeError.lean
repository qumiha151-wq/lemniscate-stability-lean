import Migration.GaugeChain

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Gauge

private theorem prodB {x y u v : ℝ} (a : |x| ≤ u) (b : |y| ≤ v) : |x*y| ≤ u*v :=
  (abs_mul ..).le.trans (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a))

private theorem sumB {x y u v : ℝ} (a : |x| ≤ u) (b : |y| ≤ v) : |x+y| ≤ u+v :=
  (abs_add_le ..).trans (add_le_add a b)

private theorem powB {x u : ℝ} (a : |x| ≤ u) (n : ℕ) : |x^n| ≤ u^n :=
  (abs_pow ..).le.trans (pow_le_pow_left₀ (abs_nonneg _) a n)

theorem scale_error {a d : ℝ} (ha : |a| ≤ 2/10^18) (hd : |d-1| ≤ 4/10^18) :
    |(1+a)*d-1| ≤ 8/10^18 := by
  have m : |d| ≤ 2 := by
    rw [show d=(d-1)+1 by ring]
    exact (sumB hd abs_one.le).trans (by norm_num)
  rw [show (1+a)*d-1 = a*d+(d-1) by ring]
  exact (sumB (prodB ha m) hd).trans (by norm_num)

theorem third_error {a b d u v w : ℝ}
    (ha : |a| ≤ 2/10^18) (hb : |b| ≤ 2/10^18) (hd : |d-1| ≤ 4/10^18)
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hw : |w| ≤ 3) :
    |closedJet a b d u v w - w| ≤ 1/10^14 := by
  have m : |d| ≤ 2 := by
    rw [show d=(d-1)+1 by ring]
    exact (sumB hd abs_one.le).trans (by norm_num)
  have lin : |(1+a)*d^3-1| ≤ 44/10^18 := by
    rw [show (1+a)*d^3-1 = ((1+a)*d-1)*d^2+(d-1)*(d+1) by ring]
    exact (sumB (prodB (scale_error ha hd) (powB m 2))
      (prodB hd (sumB m abs_one.le))).trans (by norm_num)
  have quad : |b*(7+10*a)| ≤ 16/10^18 :=
    (prodB hb (sumB (by norm_num : |(7:ℝ)| ≤ 7)
      (prodB (by norm_num : |(10:ℝ)| ≤ 10) ha))).trans (by norm_num)
  have cube : |(9+15*a)*b^2 - a*(1+a)*(2+3*a)| ≤ 6/10^18 := by
    apply (abs_sub _ _).trans
    exact (add_le_add (prodB (sumB (by norm_num : |(9:ℝ)| ≤ 9)
      (prodB (by norm_num : |(15:ℝ)| ≤ 15) ha)) (powB hb 2))
      (prodB (prodB ha (sumB abs_one.le ha)) (sumB (by norm_num : |(2:ℝ)| ≤ 2)
        (prodB (by norm_num : |(3:ℝ)| ≤ 3) ha)))).trans (by norm_num)
  rw [show closedJet a b d u v w - w =
    ((1+a)*d^3-1)*w+d^3*(b*(7+10*a)*u*v+
      ((9+15*a)*b^2-a*(1+a)*(2+3*a))*u^3) by unfold closedJet; ring]
  exact (sumB (prodB lin hw) (prodB (powB m 3)
    (sumB (prodB (prodB quad hu) hv) (prodB cube (powB hu 3))))).trans (by norm_num)

end Gauge

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.scale_error
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.third_error
