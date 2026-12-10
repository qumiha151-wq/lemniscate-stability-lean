import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedLow216V
import Migration.FourierPackedLow216Da
import Migration.FourierPackedLow216B
import Migration.FourierPackedLow216A

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source216.LowNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := lowValue F (place 128 (10*829+207)) vNumber daNumber bNumber aNumber

theorem input_eq : source216.lowInput 128 829 10 207=candidate := by
  let p:=fieldPack 128 829 10 207
  change lowValue _ _ (p vSpec angle) (p daSpec witnessA) (p bSpec witnessB) (p aSpec witnessA)=_
  dsimp only [p]
  simp only [v_number,da_number,b_number,a_number,candidate]

theorem exact_sum : let z:=source216.lowInput 128 829 10 207
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source216.LowNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source216.LowNumbers.exact_sum
