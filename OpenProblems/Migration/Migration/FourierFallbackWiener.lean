import Migration.FourierFallbackImmersion
import Migration.RestartFieldProduct

noncomputable section
open MeasureTheory Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
open Flow RestartTube RestartDuhamel

private theorem field_real_le {H : ℝ} (b : Spectrum H) (τ : Icc (0:ℝ) H) (x : ℝ) :
    |(Field.field b τ x).re|≤‖b‖ := by
  apply (Complex.abs_re_le_norm _).trans
  unfold Field.field
  calc
    _ ≤ ∑' n, ‖Field.term b τ x n‖ := norm_tsum_le_tsum_norm (Field.term_summable b τ x)
    _ ≤ ∑' n,‖b n‖ := (Field.term_summable b τ x).tsum_le_tsum (Field.term_le b τ x) (abs_summable b)
    _ = _ := abs_total b

/-- Uniform-in-time coefficient norms pay the three angular derivative
errors for every time and every angular position of the restart chart. -/
theorem neighborhood_from_spectra {H : ℝ} (h : Fin 6) (t : ℝ) (τ : Icc (0:ℝ) H)
    (v w j : ℝ→ℝ) (b₁ b₂ b₃ : Spectrum H)
    (h₁ : ‖b₁‖≤1/20000) (h₂ : ‖b₂‖≤1/4000) (h₃ : ‖b₃‖≤1/800)
    (repr : ∀x∈Icc 0 (2*Real.pi),
      v x-angularJet (source h) 1 t x=(Field.field b₁ τ x).re ∧
      w x-angularJet (source h) 2 t x=(Field.field b₂ τ x).re ∧
      j x-angularJet (source h) 3 t x=(Field.field b₃ τ x).re) :
    ∀x∈Icc 0 (2*Real.pi),
      |v x-angularJet (source h) 1 t x|≤1/20000 ∧
      |w x-angularJet (source h) 2 t x|≤1/4000 ∧ |j x-angularJet (source h) 3 t x|≤1/800 := by
  intro x hx
  obtain ⟨a,b,c⟩:=repr x hx
  rw [a,b,c]
  exact ⟨(field_real_le _ _ _).trans h₁,(field_real_le _ _ _).trans h₂,(field_real_le _ _ _).trans h₃⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix.neighborhood_from_spectra
