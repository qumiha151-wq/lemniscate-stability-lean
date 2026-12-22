import Migration.Carrier.Macro.PrincipalLower

/-! # Pointwise estimate for the signed diffusion and its errors -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {b r s c d L M T : ℝ}

def defect (M b : ℝ) (u v g : ℂ) : ℝ :=
  b*‖u‖^2 + b*(M*(‖u‖^2+‖v‖^2)-‖g‖^2)

theorem point_lower (p : 0 ≤ b) (q : b*c=1) (m : 0 ≤ M)
    (l : b*M ≤ L) (e : 1 ≤ r) (a : s^2=1) (d0 : -T*b ≤ d) (u v w y z : ℂ) :
    defect M b u v (error s c w y) ≤
      change s r (growth M T L) b d u v y z +
      2*r*energy s r b u v + divergence s r L u v w y z := by
  rw [energy_balance]
  unfold defect
  linarith only [complex_lower (L:=L) (r:=r) p q a u w y,
    mul_le_mul_of_nonneg_right (weight_lower p m ((mul_nonneg p m).trans l) e a d0)
      (sq_nonneg ‖u‖),mul_le_mul_of_nonneg_right l (sq_nonneg ‖v‖)]

theorem defect_pair {u v g U V G : ℂ} (p : 0 ≤ b)
    (h : ‖g‖^2+‖G‖^2 ≤ M*(‖u‖^2+‖v‖^2+‖U‖^2+‖V‖^2)) :
    b*(‖u‖^2+‖U‖^2) ≤ defect M b u v g + defect M b U V G := by
  unfold defect
  linarith only [mul_le_mul_of_nonneg_left h p]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.point_lower
#print axioms MigrationGeometry.Carrier.Macro.defect_pair
