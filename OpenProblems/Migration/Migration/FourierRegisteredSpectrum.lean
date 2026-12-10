import Migration.FourierSourceSpectrum
import Migration.FourierZeroCoverage176to226

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226

theorem registered_spectrum (s : CertifiedSource) (hs : s∈sources) (hw : ResidualWeights s)
    (t : ℝ) (z z₁ z₂ : ℝ → ℝ) (dz : ∀y,HasDerivAt z (z₁ y) y)
    (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫ y in (0:ℝ)..s.arrays.period,
      squareForm 0 (s.arrays.spatial .v t y) (s.arrays.spatial .w t y) (s.arrays.spatial .j t y)
        (z y) (z₁ y) (z₂ y)+(1/40-(s.row.charge:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2)) ≤
        ∫ y in (0:ℝ)..s.arrays.period,(z y)^2 :=
  s.periodic_spectrum (List.all_eq_true.mp all_zero s hs) hw t z z₁ z₂ dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226.registered_spectrum
