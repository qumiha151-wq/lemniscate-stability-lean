import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedLow215V
import Migration.FourierPackedLow215Da
import Migration.FourierPackedLow215B
import Migration.FourierPackedLow215A

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source215.LowNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := lowValue F (place 128 (10*813+203)) vNumber daNumber bNumber aNumber

theorem input_eq : source215.lowInput 128 813 10 203=candidate := by
  let p:=fieldPack 128 813 10 203
  change lowValue _ _ (p vSpec angle) (p daSpec witnessA) (p bSpec witnessB) (p aSpec witnessA)=_
  dsimp only [p]
  simp only [v_number,da_number,b_number,a_number,candidate]

theorem exact_sum : let z:=source215.lowInput 128 813 10 203
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source215.LowNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source215.LowNumbers.exact_sum
