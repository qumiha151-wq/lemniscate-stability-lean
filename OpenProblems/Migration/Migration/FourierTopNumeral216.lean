import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedTop216V
import Migration.FourierPackedTop216W
import Migration.FourierPackedTop216J
import Migration.FourierPackedTop216Dc
import Migration.FourierPackedTop216B

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source216.TopNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := topValue F (place 192 (10*1657+207)) vNumber wNumber jNumber dcNumber bNumber

theorem input_eq : source216.topInput 192 1657 10 207=candidate := by
  let p:=fieldPack 192 1657 10 207
  change topValue _ _ (p vSpec angle) (p wSpec angle) (p jSpec angle) (p dcSpec witnessC) (p bSpec witnessB)=_
  dsimp only [p]
  simp only [v_number,w_number,j_number,dc_number,b_number,candidate]

theorem exact_sum : let z:=source216.topInput 192 1657 10 207
    (fastNorm 192 18 z.1+fastNorm 192 18 z.2)=certifiedRow.norm0 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source216.TopNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source216.TopNumbers.exact_sum
