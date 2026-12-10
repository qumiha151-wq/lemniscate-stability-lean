import Migration.FourierFastWeight
import Migration.FourierTopNumeral216
import Migration.FourierLowNumeral216
import Migration.FourierCross216
import Migration.FourierRegisteredSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source216
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_box (k : FieldIndex) : source216.fieldBox 10 207 k := by
  unfold CertifiedSource.fieldBox
  cases k <;> decide +kernel

theorem low_integer : let z:=source216.lowInput 128 829 10 207
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := LowNumbers.exact_sum

theorem top_integer : let z:=source216.topInput 192 1657 10 207
    fastNorm 192 18 z.1+fastNorm 192 18 z.2=certifiedRow.norm0 := TopNumbers.exact_sum

theorem low_weight_exact : (F:ℝ)^2*weight source216.lowPoly=(certifiedRow.norm1:ℝ) := by
  have small:=source216.low_size 128 (by decide +kernel)
  have slow:=source216.low_digits 128 829 10 207 16 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 128 16 _ _ (by decide) slow small]
  exact_mod_cast low_integer

theorem top_weight_exact : weight source216.topPoly=(certifiedRow.norm0:ℝ) := by
  have small:=source216.top_size 192 (by decide +kernel)
  have slow:=source216.top_digits 192 1657 10 207 18 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 192 18 _ _ (by decide) slow small]
  exact_mod_cast top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source216
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source216.top_weight_exact
