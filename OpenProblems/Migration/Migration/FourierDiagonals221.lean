import Migration.FourierFastWeight
import Migration.FourierTopNumeral221
import Migration.FourierCross221
import Migration.FourierRegisteredSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source221
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_box (k : FieldIndex) : source221.fieldBox 10 138 k := by
  unfold CertifiedSource.fieldBox
  cases k <;> decide +kernel

theorem low_integer : let z:=source221.lowInput 128 553 10 138
    F^2*(fastNorm 128 15 z.1+fastNorm 128 15 z.2)=certifiedRow.norm1 := by decide +kernel

theorem top_integer : let z:=source221.topInput 192 1105 10 138
    fastNorm 192 17 z.1+fastNorm 192 17 z.2=certifiedRow.norm0 := TopNumbers.exact_sum

theorem low_weight_exact : (F:ℝ)^2*weight source221.lowPoly=(certifiedRow.norm1:ℝ) := by
  have small:=source221.low_size 128 (by decide +kernel)
  have slow:=source221.low_digits 128 553 10 138 15 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 128 15 _ _ (by decide) slow small]
  exact_mod_cast low_integer

theorem top_weight_exact : weight source221.topPoly=(certifiedRow.norm0:ℝ) := by
  have small:=source221.top_size 192 (by decide +kernel)
  have slow:=source221.top_digits 192 1105 10 138 17 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 192 17 _ _ (by decide) slow small]
  exact_mod_cast top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source221
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source221.top_weight_exact
