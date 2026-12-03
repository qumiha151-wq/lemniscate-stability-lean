import Migration.CrossRawLowerMargin
import Migration.CrossRawLowVerified

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
open FourierWitness Source226

theorem actual_low_weight :
    (F:ℝ)^2*weight (lowPolynomial F vPoly daPoly bPoly aPoly)=(certifiedRow.norm1:ℝ) := by
  rw [low_digits_weight]
  exact_mod_cast exact_low_integer

theorem actual_low_bound (t x : ℝ) :
    |riccati11 (vField t x).center (daField t x).center (bField t x).center
      (aField t x).center-1/40|≤(certifiedRow.norm1:ℝ)/(40*(F:ℝ)^4) := by
  have hF : 0<(F:ℝ) := by norm_num [F]
  apply (le_div_iff₀ (by positivity)).2
  rw [←actual_low_weight]
  linarith only [mul_le_mul_of_nonneg_left (low_center_bound t x) (sq_nonneg (F:ℝ))]

theorem actual_lower_margin (t x : ℝ) :
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+
      |riccati01 (dbField t x).actual (cField t x).actual (bField t x).actual (aField t x).actual|≤
      riccati11 (vField t x).actual (daField t x).actual (bField t x).actual (aField t x).actual :=
  lower_matrix_margin certifiedRow row_passes _ _ _ _ _ _
    (v_agrees t x) (da_agrees t x) (b_agrees t x) (a_agrees t x) (db_agrees t x) (c_agrees t x)
    (actual_low_bound t x) (actual_cross_bound t x)

theorem source226_margin_value :
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale=24520525891/10^12 := by
  have h : certifiedRow.charge=479474109 := by decide +kernel
  rw [h]
  norm_num [MixedCertificate.scale]

theorem actual_lower_gap (t x : ℝ) :
    24520525891/10^12+|riccati01 (dbField t x).actual (cField t x).actual
      (bField t x).actual (aField t x).actual|≤
      riccati11 (vField t x).actual (daField t x).actual (bField t x).actual (aField t x).actual := by
  simpa only [source226_margin_value] using actual_lower_margin t x

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete.actual_lower_gap
