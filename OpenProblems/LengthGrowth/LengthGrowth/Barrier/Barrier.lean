import LengthGrowth.Barrier.Endpoints
import LengthGrowth.Barrier.State
import LengthGrowth.Barrier.DirectionA
import LengthGrowth.Barrier.DirectionB

/-! Verification of the common barrier polynomial. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-! One bound for both the error and its scaled differences. -/

namespace Data
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem scalar_check : Budget core colA colB radius := by decide +kernel

theorem verified : Checked core colA colB radius where
  core := core_size
  left := colA_size
  right := colB_size
  scalar := radius_size
  state := core_check
  a := colA_check
  b := colB_check
  bound := scalar_check

end Data

end

end LengthGrowth.Barrier
