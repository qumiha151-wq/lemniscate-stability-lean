import Migration.Carrier.Macro.AdjointEnergy

/-! # Continuity up to the time endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b M T L s t : ℝ} {c : ℝ → ℝ → ℝ}

namespace Field
variable (f : Field a b) (g : Reciprocal a b M T L c) (s : ℝ)

theorem en_cont : Continuous (Function.uncurry (f.en g s)) := by
  have u := f.cu
  have v := f.cx
  have w := g.cw
  unfold en energy
  unfold Function.uncurry at *
  unfold rate
  fun_prop

theorem dt_cont : Continuous (Function.uncurry (f.dt g s)) := by
  have u := f.cu
  have v := f.cx
  have w := g.cw
  have d := g.cd
  have y := f.cy
  have z := f.cz
  unfold dt change dot
  unfold Function.uncurry at *
  unfold rate
  fun_prop

theorem dx_cont (L k : ℝ) : Continuous (Function.uncurry (f.dx s L k)) := by
  have u := f.cu
  have v := f.cx
  have w := f.cxx
  have y := f.cy
  have z := f.cz
  unfold dx divergence dot
  unfold Function.uncurry at *
  unfold rate
  fun_prop

end Field

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Field.en_cont
#print axioms MigrationGeometry.Carrier.Macro.Field.dt_cont
#print axioms MigrationGeometry.Carrier.Macro.Field.dx_cont
