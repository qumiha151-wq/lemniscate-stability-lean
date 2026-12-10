import Migration.FourierFastWeight
import Migration.FourierBatch200to226
import Migration.FourierPackedTop223V
import Migration.FourierPackedTop223W
import Migration.FourierPackedTop223J
import Migration.FourierPackedTop223Dc
import Migration.FourierPackedTop223B

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source223.TopNumbers
open CrossRaw SourceBatch200to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def candidate := topValue F (place 192 (10*993+124)) vNumber wNumber jNumber dcNumber bNumber

theorem input_eq : source223.topInput 192 993 10 124=candidate := by
  let p:=fieldPack 192 993 10 124
  change topValue _ _ (p vSpec angle) (p wSpec angle) (p jSpec angle) (p dcSpec witnessC) (p bSpec witnessB)=_
  dsimp only [p]
  simp only [v_number,w_number,j_number,dc_number,b_number,candidate]

theorem exact_sum : let z:=source223.topInput 192 993 10 124
    (fastNorm 192 17 z.1+fastNorm 192 17 z.2)=certifiedRow.norm0 := by
  dsimp only
  rw [input_eq]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source223.TopNumbers
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source223.TopNumbers.exact_sum
