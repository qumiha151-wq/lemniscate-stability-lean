import Migration.CrossRawSpatialClock
import Migration.FourierSource226Margin

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source226
open FourierWitness

abbrev beta : ℝ := 4096/18741
abbrev span : ℝ := 2*Real.pi/beta

/-- A spatial field in the derivative units of interval 226. -/
abbrev sourceField (l : List Raw) (den m : ℕ) (t : ℝ) :=
  spatialField l den m t beta

private theorem field_eq (l : List Raw) (m den : ℕ) (hden : 0<den) (t y : ℝ) :
    (rawField ⟨m,18741,4096,den,4398046511104⟩ l t (beta*y)).actual =
      sourceField l den m t y :=
  rawField_actual_spatial _ _ _ _ (show 0<(18741:ℕ) by decide) hden
    (show 0<(4398046511104:ℕ) by decide)

/-- Periodic integration by parts uses the actual spatial derivatives of
the original trigonometric arrays in the normalized arclength variable. -/
theorem spectral_from_weights
    (h₀ : weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly)=(certifiedRow.norm0:ℝ))
    (h₁ : (F:ℝ)^2*weight (lowPolynomial F vPoly daPoly bPoly aPoly)=(certifiedRow.norm1:ℝ))
    (hX : 40*(F:ℝ)^2*weight (crossPolynomial F dbPoly cPoly bPoly aPoly)=(certifiedRow.normX:ℝ))
    (t : ℝ) (z z₁ z₂ : ℝ → ℝ) (dz : ∀y, HasDerivAt z (z₁ y) y)
    (dz₁ : ∀y, HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z span=z 0) (pz₁ : z₁ span=z₁ 0) :
    (∫ y in (0:ℝ)..span,
      squareForm 0 (sourceField angle (2^57) 1 t y) (sourceField angle (2^57) 2 t y)
        (sourceField angle (2^57) 3 t y) (z y) (z₁ y) (z₂ y) +
        (1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2)) ≤
      ∫ y in (0:ℝ)..span, (z y)^2 := by
  have ends (l : List Raw) : sourceField l F 0 t span=sourceField l F 0 t 0 :=
    spatialField_ends _ _ _ _ _ (by norm_num [beta])
  have at_phase (y : ℝ) := raw_matrix_margin_of_weights h₀ h₁ hX t (beta*y)
  simp (disch := decide) only [vField,wField,jField,dcField,dbField,daField,cField,bField,aField,
    vSpec,wSpec,jSpec,dcSpec,dbSpec,daSpec,cSpec,bSpec,aSpec,field_eq] at at_phase
  exact periodic_riccati_bound _ _ _ z z₁ z₂
    (sourceField witnessC F 0 t) (sourceField witnessC F 1 t)
    (sourceField witnessB F 0 t) (sourceField witnessB F 1 t)
    (sourceField witnessA F 0 t) (sourceField witnessA F 1 t)
    (by dsimp [span,beta]; positivity)
    (fun y=>spatialField_deriv _ _ _ _ _ y) (fun y=>spatialField_deriv _ _ _ _ _ y)
    (fun y=>spatialField_deriv _ _ _ _ _ y)
    dz dz₁ (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    cz₂ (spatialField_continuous ..) (spatialField_continuous ..) (spatialField_continuous ..)
    (ends _) (ends _) (ends _) pz pz₁ (fun y _=>(at_phase y).1) (fun y _=>(at_phase y).2)

end MigrationGeometry.NormalJacobi.Rounding.Input.Source226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.spectral_from_weights
