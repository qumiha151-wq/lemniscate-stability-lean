import Migration.FourierDiagonals223

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source223
open SourceBatch200to226

theorem residual_weights : ResidualWeights source223 :=
  ⟨top_weight_exact,low_weight_exact,cross_weight_exact⟩

theorem margin_value : (1/40:ℝ)-(certifiedRow.charge:ℝ)/MixedCertificate.scale=(-4263508153)/10^12 := by
  have q : certifiedRow.charge=29263508153 := by decide +kernel
  rw [q]
  norm_num [MixedCertificate.scale]

theorem actual_matrix_bound (t x u v : ℝ) :
    let g:=fun k=>(source223.arrays.value k t x).actual
    (-4263508153)/10^12*(u^2+v^2) ≤
      riccati00 (g .v) (g .w) (g .j) (g .dc) (g .b)*u^2+
      2*riccati01 (g .db) (g .c) (g .b) (g .a)*u*v+
      riccati11 (g .v) (g .da) (g .b) (g .a)*v^2 := by
  have h:=source223.real_matrix VerifiedZero.source223 residual_weights t x
  dsimp only at h
  rw [show (1/40:ℝ)-(source223.row.charge:ℝ)/MixedCertificate.scale=(-4263508153)/10^12 from margin_value] at h
  exact riccati_margin h.1 h.2

theorem periodic_spectrum (t : ℝ) (z z₁ z₂ : ℝ → ℝ)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y)
    (cz₂ : Continuous z₂) (pz : z source223.arrays.period=z 0) (pz₁ : z₁ source223.arrays.period=z₁ 0) :
    (∫ y in (0:ℝ)..source223.arrays.period,
      squareForm 0 (source223.arrays.spatial .v t y) (source223.arrays.spatial .w t y)
        (source223.arrays.spatial .j t y) (z y) (z₁ y) (z₂ y)+
          ((-4263508153)/10^12)*((z y)^2+(z₁ y)^2)) ≤
        ∫ y in (0:ℝ)..source223.arrays.period,(z y)^2 := by
  rw [←margin_value]
  exact source223.periodic_spectrum VerifiedZero.source223 residual_weights t z z₁ z₂ dz dz₁ cz₂ pz pz₁

end MigrationGeometry.NormalJacobi.Rounding.Input.Source223
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source223.periodic_spectrum
