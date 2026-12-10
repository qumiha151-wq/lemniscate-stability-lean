import Migration.FourierFastWeight
import Migration.FourierTopNumeral217
import Migration.FourierLowNumeral217
import Migration.FourierCross217
import Migration.FourierRegisteredSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source217
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_box (k : FieldIndex) : source217.fieldBox 10 202 k := by
  unfold CertifiedSource.fieldBox
  cases k <;> decide +kernel

theorem low_integer : let z:=source217.lowInput 128 809 10 202
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := LowNumbers.exact_sum

theorem top_integer : let z:=source217.topInput 192 1617 10 202
    fastNorm 192 17 z.1+fastNorm 192 17 z.2=certifiedRow.norm0 := TopNumbers.exact_sum

theorem low_weight_exact : (F:ℝ)^2*weight source217.lowPoly=(certifiedRow.norm1:ℝ) := by
  have small:=source217.low_size 128 (by decide +kernel)
  have slow:=source217.low_digits 128 809 10 202 16 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 128 16 _ _ (by decide) slow small]
  exact_mod_cast low_integer

theorem top_weight_exact : weight source217.topPoly=(certifiedRow.norm0:ℝ) := by
  have small:=source217.top_size 192 (by decide +kernel)
  have slow:=source217.top_digits 192 1617 10 202 17 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 192 17 _ _ (by decide) slow small]
  exact_mod_cast top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source217
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source217.top_weight_exact
