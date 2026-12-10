import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedTop222V
import Migration.FourierPackedTop222W
import Migration.FourierPackedTop222J
import Migration.FourierPackedTop222Dc
import Migration.FourierPackedTop222B

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source222.TopNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := topValue F (place 192 (10*1041+130)) vNumber wNumber jNumber dcNumber bNumber

theorem input_eq : source222.topInput 192 1041 10 130=candidate := by
  let p:=fieldPack 192 1041 10 130
  change topValue _ _ (p vSpec angle) (p wSpec angle) (p jSpec angle) (p dcSpec witnessC) (p bSpec witnessB)=_
  dsimp only [p]
  simp only [v_number,w_number,j_number,dc_number,b_number,candidate]

theorem exact_sum : let z:=source222.topInput 192 1041 10 130
    (fastNorm 192 17 z.1+fastNorm 192 17 z.2)=certifiedRow.norm0 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source222.TopNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source222.TopNumbers.exact_sum
