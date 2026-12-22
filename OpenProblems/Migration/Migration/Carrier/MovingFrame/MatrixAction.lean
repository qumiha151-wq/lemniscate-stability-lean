import Migration.Carrier.MovingFrame.MatrixFamily

/-! # Pointwise algebra in a moving frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (M N : Mat) (t x : ℝ) (v w : Vec)

theorem act_plus : act (plus M N) t x v = act M t x v + act N t x v := by
  funext i
  simp only [act,plus,Factor.atTime,Evolution.slice,Pi.add_apply]
  ring

theorem act_minus : act (minus M N) t x v = act M t x v - act N t x v := by
  funext i
  simp only [act,minus,Factor.atTime,Evolution.slice,Pi.sub_apply]
  ring

theorem act_compose : act (compose M N) t x v = act M t x (act N t x v) := by
  funext i
  simp only [act,compose,Factor.atTime,Evolution.slice]
  ring

theorem act_add : act M t x (v+w) = act M t x v + act M t x w := by
  funext i
  simp only [act,Pi.add_apply,mul_add]
  ring

theorem act_sub : act M t x (v-w) = act M t x v - act M t x w := by
  funext i
  simp only [act,Pi.sub_apply,mul_sub]
  ring

theorem act_zero : act M t x 0 = 0 := by
  funext i
  simp [act]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.act_plus
#print axioms MigrationGeometry.Carrier.MovingFrame.act_minus
#print axioms MigrationGeometry.Carrier.MovingFrame.act_compose
#print axioms MigrationGeometry.Carrier.MovingFrame.act_sub
