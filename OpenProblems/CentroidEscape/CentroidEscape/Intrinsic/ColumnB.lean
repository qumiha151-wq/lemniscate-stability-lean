import CentroidEscape.Intrinsic.Coefficients

/-! Five residual checks for the second column. -/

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

theorem dirB_mass : Bounded dirB := by decide +kernel

theorem dirB_residual : Response center dirB := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Data

end

end CentroidEscape.Intrinsic
