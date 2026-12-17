import CentroidEscape.Intrinsic.Coefficients

/-! Five residual checks for the third column. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Data
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem dirC_mass : Bounded dirC := by decide +kernel

theorem dirC_residual : Response center dirC := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Data

end

end CentroidEscape.Intrinsic
