import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedTop217V
import Migration.FourierPackedTop217W
import Migration.FourierPackedTop217J
import Migration.FourierPackedTop217Dc
import Migration.FourierPackedTop217B

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source217.TopNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := topValue F (place 192 (10*1617+202)) vNumber wNumber jNumber dcNumber bNumber

theorem input_eq : source217.topInput 192 1617 10 202=candidate := by
  let p:=fieldPack 192 1617 10 202
  change topValue _ _ (p vSpec angle) (p wSpec angle) (p jSpec angle) (p dcSpec witnessC) (p bSpec witnessB)=_
  dsimp only [p]
  simp only [v_number,w_number,j_number,dc_number,b_number,candidate]

theorem exact_sum : let z:=source217.topInput 192 1617 10 202
    (fastNorm 192 17 z.1+fastNorm 192 17 z.2)=certifiedRow.norm0 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source217.TopNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source217.TopNumbers.exact_sum
