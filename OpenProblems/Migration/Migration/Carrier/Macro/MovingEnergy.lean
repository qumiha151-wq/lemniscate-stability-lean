import Migration.Carrier.Center.CenterInverse

/-! # An indefinite energy with a scalar moving weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

/-- Real scalar product of the complexified components. -/
def dot (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

theorem dot_self (z : ℂ) : dot z z = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  rfl

def growth (M T L : ℝ) : ℝ := 1 + M + T + L^2 + L

def energy (s r b : ℝ) (u v : ℂ) : ℝ := -s*‖v‖^2 + r*b*‖u‖^2

def change (s r k b d : ℝ) (u v y z : ℂ) : ℝ :=
  -s*(2*dot v z) + (k*r*b+r*d)*‖u‖^2 + r*b*(2*dot u y)

def flux (s r L : ℝ) (u v y : ℂ) : ℝ :=
  2*s*(dot v y+r*dot v u) + L*dot u v

def divergence (s r L : ℝ) (u v w y z : ℂ) : ℝ :=
  2*s*(dot w y+dot v z+r*(dot w u+dot v v)) + L*(dot v v+dot u w)

def error (s c : ℝ) (w y : ℂ) : ℂ := y - (s*c) • w

def shifted (s r c : ℝ) (u w : ℂ) : ℂ := (s*c) • w + r • u

theorem energy_balance (s r k b d L : ℝ) (u v w y z : ℂ) :
    change s r k b d u v y z + 2*r*energy s r b u v + divergence s r L u v w y z =
      2*(s*dot w y + s*r*dot w u + r*b*dot u y + r^2*b*‖u‖^2) +
      (k*r*b+r*d)*‖u‖^2 + L*(‖v‖^2+dot u w) := by
  unfold change energy divergence
  rw [dot_self]
  ring

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.energy_balance
