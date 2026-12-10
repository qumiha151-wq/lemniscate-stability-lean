import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedLow217V
import Migration.FourierPackedLow217Da
import Migration.FourierPackedLow217B
import Migration.FourierPackedLow217A

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source217.LowNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := lowValue F (place 128 (10*809+202)) vNumber daNumber bNumber aNumber

theorem input_eq : source217.lowInput 128 809 10 202=candidate := by
  let p:=fieldPack 128 809 10 202
  change lowValue _ _ (p vSpec angle) (p daSpec witnessA) (p bSpec witnessB) (p aSpec witnessA)=_
  dsimp only [p]
  simp only [v_number,da_number,b_number,a_number,candidate]

theorem exact_sum : let z:=source217.lowInput 128 809 10 202
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source217.LowNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source217.LowNumbers.exact_sum
