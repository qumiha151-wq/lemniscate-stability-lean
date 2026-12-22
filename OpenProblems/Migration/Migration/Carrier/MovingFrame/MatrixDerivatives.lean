import Migration.Carrier.MovingFrame.MatrixAction

/-! # Differentiation of a matrix acting on a vector -/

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

theorem act_x {u : ℝ → Vec} (h : ∀ i, HasDerivAt (fun y => u y i) (v i) x) (i : Bool) :
    HasDerivAt (fun y => act M t y (u y) i)
      ((act (dx M) t x (u x) + act M t x v) i) x := by
  apply ((((M i false).deriv t x).mul (h false)).add
    (((M i true).deriv t x).mul (h true))).congr_deriv
  simp only [act,dx,Pi.add_apply]
  ring

theorem act_t {u : ℝ → Vec} (h : ∀ i, HasDerivAt (fun s => u s i) (v i) t) (i : Bool) :
    HasDerivAt (fun s => act M s x (u s) i)
      ((act (dt M) t x (u t) + act M t x v) i) t := by
  apply (((dt_deriv (M i false) t x).mul (h false)).add
    ((dt_deriv (M i true) t x).mul (h true))).congr_deriv
  simp only [act,dt,Pi.add_apply,Factor.atTime,Evolution.slice]
  ring

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.act_x
#print axioms MigrationGeometry.Carrier.MovingFrame.act_t
