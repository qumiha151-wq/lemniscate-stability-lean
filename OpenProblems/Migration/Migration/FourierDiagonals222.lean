import Migration.FourierFastWeight
import Migration.FourierTopNumeral222
import Migration.FourierCross222
import Migration.FourierRegisteredSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source222
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_box (k : FieldIndex) : source222.fieldBox 10 130 k := by
  unfold CertifiedSource.fieldBox
  cases k <;> decide +kernel

theorem low_integer : let z:=source222.lowInput 128 521 10 130
    F^2*(fastNorm 128 15 z.1+fastNorm 128 15 z.2)=certifiedRow.norm1 := by decide +kernel

theorem top_integer : let z:=source222.topInput 192 1041 10 130
    fastNorm 192 17 z.1+fastNorm 192 17 z.2=certifiedRow.norm0 := TopNumbers.exact_sum

theorem low_weight_exact : (F:ℝ)^2*weight source222.lowPoly=(certifiedRow.norm1:ℝ) := by
  have small:=source222.low_size 128 (by decide +kernel)
  have slow:=source222.low_digits 128 521 10 130 15 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 128 15 _ _ (by decide) slow small]
  exact_mod_cast low_integer

theorem top_weight_exact : weight source222.topPoly=(certifiedRow.norm0:ℝ) := by
  have small:=source222.top_size 192 (by decide +kernel)
  have slow:=source222.top_digits 192 1041 10 130 17 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 192 17 _ _ (by decide) slow small]
  exact_mod_cast top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source222
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source222.top_weight_exact
