import CentroidEscape.Intrinsic.Coefficients

/-! Mean square, endpoint conditions and observations. -/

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

theorem mean : MeanSmall center := by decide +kernel

theorem close : Stops model := by decide +kernel

theorem sample : Seen model := by decide +kernel

end Data

end

end CentroidEscape.Intrinsic
