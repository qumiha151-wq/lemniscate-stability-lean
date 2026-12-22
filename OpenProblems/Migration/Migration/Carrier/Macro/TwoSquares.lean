import Migration.Carrier.Macro.MovingEnergy

/-! # Complete the principal square for either direction of diffusion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

theorem principal_square (b r s L u w y P : ℝ)
    (h : b*P = s*w+r*b*u) (v : s^2=1) :
    2*(s*w*y+s*r*w*u+r*b*u*y+r^2*b*u^2)+L*u*w =
      b*((y+r*u)^2-(y+r*u-P)^2+(P+s*(L/2)*u)^2-(L^2/4+s*L*r)*u^2) := by
  linear_combination -(2*(y+r*u)+s*L*u)*h - (L*u*w+b*L^2*u^2/4)*v

theorem square_lower (b r s L c u w y : ℝ)
    (p : 0 ≤ b) (q : b*c=1) (v : s^2=1) :
    -b*(y-s*c*w)^2-b*(L^2/4+s*L*r)*u^2 ≤
      2*(s*w*y+s*r*w*u+r*b*u*y+r^2*b*u^2)+L*u*w := by
  rw [principal_square _ _ _ _ _ _ _ (s*c*w+r*u) (by linear_combination s*w*q) v,
    show y+r*u-(s*c*w+r*u)=y-s*c*w by ring]
  linarith only [mul_nonneg p (sq_nonneg (y+r*u)),
    mul_nonneg p (sq_nonneg (s*c*w+r*u+s*(L/2)*u))]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.principal_square
#print axioms MigrationGeometry.Carrier.Macro.square_lower
