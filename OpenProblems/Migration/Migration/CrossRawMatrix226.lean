import Migration.TopConcreteNorm226
import Migration.CrossRawLowMargin226
import Migration.CrossRawSpectral226

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
open FourierWitness Source226

theorem actual_top_weight : weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly)=
    (certifiedRow.norm0:ℝ) := by
  rw [top_digits_weight]
  exact_mod_cast exact_top_integer

/-- The original angular data and three Riccati witness arrays imply
a uniform positive lower bound at every real pair of phases. -/
theorem actual_matrix_bound (t x u v : ℝ) :
    24520525891/10^12*(u^2+v^2) ≤
      riccati00 (vField t x).actual (wField t x).actual (jField t x).actual
        (dcField t x).actual (bField t x).actual*u^2+
      2*riccati01 (dbField t x).actual (cField t x).actual
        (bField t x).actual (aField t x).actual*u*v+
      riccati11 (vField t x).actual (daField t x).actual
        (bField t x).actual (aField t x).actual*v^2 := by
  have h := raw_matrix_margin_of_weights actual_top_weight actual_low_weight actual_cross_weight t x
  rw [source226_margin_value] at h
  exact riccati_margin h.1 h.2

/-- The source arrays control the integrated form for every twice
differentiable periodic variation with continuous second derivative. -/
theorem actual_periodic_bound (t : ℝ) (z z₁ z₂ : ℝ → ℝ)
    (dz : ∀y, HasDerivAt z (z₁ y) y) (dz₁ : ∀y, HasDerivAt z₁ (z₂ y) y)
    (cz₂ : Continuous z₂) (pz : z span=z 0) (pz₁ : z₁ span=z₁ 0) :
    (∫ y in (0:ℝ)..span,
      squareForm 0 (sourceField angle (2^57) 1 t y) (sourceField angle (2^57) 2 t y)
        (sourceField angle (2^57) 3 t y) (z y) (z₁ y) (z₂ y) +
        24520525891/10^12*((z y)^2+(z₁ y)^2)) ≤ ∫ y in (0:ℝ)..span, (z y)^2 := by
  simpa only [source226_margin_value] using spectral_from_weights actual_top_weight
    actual_low_weight actual_cross_weight t z z₁ z₂ dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.Concrete.actual_periodic_bound
