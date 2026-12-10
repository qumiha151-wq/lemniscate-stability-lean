import Migration.FourierDiagonals221

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source221
open SourceBatch200to226

theorem residual_weights : ResidualWeights source221 :=
  ⟨top_weight_exact,low_weight_exact,cross_weight_exact⟩

theorem margin_value : (1/40:ℝ)-(certifiedRow.charge:ℝ)/MixedCertificate.scale=(23803213624)/10^12 := by
  have q : certifiedRow.charge=1196786376 := by decide +kernel
  rw [q]
  norm_num [MixedCertificate.scale]

theorem actual_matrix_bound (t x u v : ℝ) :
    let g:=fun k=>(source221.arrays.value k t x).actual
    (23803213624)/10^12*(u^2+v^2) ≤
      riccati00 (g .v) (g .w) (g .j) (g .dc) (g .b)*u^2+
      2*riccati01 (g .db) (g .c) (g .b) (g .a)*u*v+
      riccati11 (g .v) (g .da) (g .b) (g .a)*v^2 := by
  have h:=source221.real_matrix VerifiedZero.source221 residual_weights t x
  dsimp only at h
  rw [show (1/40:ℝ)-(source221.row.charge:ℝ)/MixedCertificate.scale=(23803213624)/10^12 from margin_value] at h
  exact riccati_margin h.1 h.2

theorem periodic_spectrum (t : ℝ) (z z₁ z₂ : ℝ → ℝ)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y)
    (cz₂ : Continuous z₂) (pz : z source221.arrays.period=z 0) (pz₁ : z₁ source221.arrays.period=z₁ 0) :
    (∫ y in (0:ℝ)..source221.arrays.period,
      squareForm 0 (source221.arrays.spatial .v t y) (source221.arrays.spatial .w t y)
        (source221.arrays.spatial .j t y) (z y) (z₁ y) (z₂ y)+
          ((23803213624)/10^12)*((z y)^2+(z₁ y)^2)) ≤
        ∫ y in (0:ℝ)..source221.arrays.period,(z y)^2 := by
  rw [←margin_value]
  exact source221.periodic_spectrum VerifiedZero.source221 residual_weights t z z₁ z₂ dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input.Source221
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source221.periodic_spectrum
