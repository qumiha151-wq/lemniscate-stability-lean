import LengthGrowth.Barrier.Coefficients

/-! First response to the two shooting parameters. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-! Four weighted residual inequalities for the first direction. -/

namespace Data
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem colA_check : Response core colA := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Data

end

end LengthGrowth.Barrier
