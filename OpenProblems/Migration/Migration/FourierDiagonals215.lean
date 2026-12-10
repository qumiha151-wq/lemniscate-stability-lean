import Migration.FourierFastWeight
import Migration.FourierTopNumeral215
import Migration.FourierLowNumeral215
import Migration.FourierCross215
import Migration.FourierRegisteredSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source215
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_box (k : FieldIndex) : source215.fieldBox 10 203 k := by
  unfold CertifiedSource.fieldBox
  cases k <;> decide +kernel

theorem low_integer : let z:=source215.lowInput 128 813 10 203
    F^2*(fastNorm 128 16 z.1+fastNorm 128 16 z.2)=certifiedRow.norm1 := LowNumbers.exact_sum

theorem top_integer : let z:=source215.topInput 192 1625 10 203
    fastNorm 192 18 z.1+fastNorm 192 18 z.2=certifiedRow.norm0 := TopNumbers.exact_sum

theorem low_weight_exact : (F:ℝ)^2*weight source215.lowPoly=(certifiedRow.norm1:ℝ) := by
  have small:=source215.low_size 128 (by decide +kernel)
  have slow:=source215.low_digits 128 813 10 203 16 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 128 16 _ _ (by decide) slow small]
  exact_mod_cast low_integer

theorem top_weight_exact : weight source215.topPoly=(certifiedRow.norm0:ℝ) := by
  have small:=source215.top_size 192 (by decide +kernel)
  have slow:=source215.top_digits 192 1625 10 203 18 (by decide) diagonal_box
    (by decide) (by decide) (by decide) small
  rw [weight_using_masks 192 18 _ _ (by decide) slow small]
  exact_mod_cast top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source215
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source215.top_weight_exact
