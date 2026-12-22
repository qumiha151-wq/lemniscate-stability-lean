import Migration.Carrier.PhaseLinear.AuxiliarySpeed

/-! # Two real coordinates inside the complexified coefficient space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

def pair (z : ℂ) : Vec := fun i => if i then ↑z.im else ↑z.re

def axis (i : Bool) : ℂ := if i then Complex.I else 1

theorem pair_add (z w : ℂ) : pair (z+w) = pair z + pair w := by
  funext i
  cases i <;> simp [pair]

theorem pair_sub (z w : ℂ) : pair (z-w) = pair z - pair w := by
  funext i
  cases i <;> simp [pair]

theorem pair_real (r : ℝ) (z : ℂ) (i : Bool) :
    pair (r • z) i = (r:ℂ) * pair z i := by
  cases i <;> simp [pair,Complex.real_smul]

theorem pair_zero : pair 0 = 0 := by
  funext i
  simp [pair]

theorem pair_expansion {f : ℂ → ℂ} (h : IsLinearMap ℝ f) (z : ℂ) (i : Bool) :
    pair (f z) i = pair (f 1) i * pair z false + pair (f Complex.I) i * pair z true := by
  have k : f z = z.re • f 1 + z.im • f Complex.I := by
    rw [← h.map_smul,← h.map_smul,← h.map_add,Complex.real_smul,Complex.real_smul,
      mul_one,Complex.re_add_im]
  rw [k,pair_add,Pi.add_apply,pair_real,pair_real]
  change _ = _ * (z.re:ℂ) + _ * (z.im:ℂ)
  ring

theorem act_axis (M : Mat) (t x : ℝ) (i j : Bool) :
    act M t x (pair (axis j)) i = (M i j).atTime t x := by
  cases j <;> simp [act,axis,pair]

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.pair_real
#print axioms MigrationGeometry.Carrier.PhaseLinear.pair_expansion
#print axioms MigrationGeometry.Carrier.PhaseLinear.act_axis
