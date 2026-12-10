import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedLow218V
import Migration.FourierPackedLow218Da
import Migration.FourierPackedLow218B
import Migration.FourierPackedLow218A

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source218.LowNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := lowValue F (place 128 (10*757+189)) vNumber daNumber bNumber aNumber

theorem input_eq : source218.lowInput 128 757 10 189=candidate := by
  let p:=fieldPack 128 757 10 189
  change lowValue _ _ (p vSpec angle) (p daSpec witnessA) (p bSpec witnessB) (p aSpec witnessA)=_
  dsimp only [p]
  simp only [v_number,da_number,b_number,a_number,candidate]

theorem exact_sum : let z:=source218.lowInput 128 757 10 189
    F^2*(fastNorm 128 15 z.1+fastNorm 128 15 z.2)=certifiedRow.norm1 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source218.LowNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source218.LowNumbers.exact_sum
