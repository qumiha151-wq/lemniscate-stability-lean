import Migration.Carrier.Frequency.PeriodicConstraint

/-! # Phase-dependent and periodic gaps for the cell eigen-equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

variable {ξ μ : ℝ} {f : ℝ → ℂ}

theorem CellEigen.nonzero (e : CellEigen jacU jacV ξ μ f) (h : ‖e.vec‖ = 1) : f ≠ 0 := by
  have t := basis_mass modes _ h
  intro l
  have z (n : ℤ) : inner ℂ (modes n) e.vec = 0 := by
    rw [← e.coeff,l]
    simp [cf,avg]
  have a := t.tsum_eq
  simp [z] at a

theorem jacobi_bloch_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ {ξ μ : ℝ} {f : ℝ → ℂ},
    CellEigen jacU jacV ξ μ f → f ≠ 0 → δ * ‖phase ξ - 1‖^2 ≤ |μ| := by
  obtain ⟨δ,h,s⟩ := Jet.bloch_gap
  refine ⟨δ,h,?_⟩
  intro ξ μ f e n
  obtain ⟨V,W,v,q,u⟩ := e.jets
  have y := s V W _ _ (tone_norm ξ _) q (v.symm ▸ n) u
  rwa [Complex.norm_real,Real.norm_eq_abs] at y

theorem jacobi_periodic_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ {μ : ℝ} {f : ℝ → ℂ},
    CellEigen jacU jacV 0 μ f → μ ≠ 0 → f ≠ 0 → δ ≤ |μ| := by
  obtain ⟨δ,h,s⟩ := Jet.periodic_gap
  refine ⟨δ,h,?_⟩
  intro μ f e d n
  obtain ⟨V,W,v,q,u⟩ := e.jets
  obtain ⟨b,c⟩ := jet_constrained d q u
  have y := s V W _ b c (v.symm ▸ n) u
  rwa [Complex.norm_real,Real.norm_eq_abs] at y

def Separated (ρ ξ μ : ℝ) := ρ ≤ ‖phase ξ - 1‖ ∨ (ξ = 0 ∧ μ ≠ 0)

theorem jacobi_gap (ρ : ℝ) (p : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ξ μ : ℝ} {f : ℝ → ℂ}, CellEigen jacU jacV ξ μ f → f ≠ 0 →
      Separated ρ ξ μ → δ ≤ |μ| := by
  obtain ⟨d,h,s⟩ := jacobi_bloch_gap
  obtain ⟨D,j,k⟩ := jacobi_periodic_gap
  refine ⟨min (d*ρ^2) D,by positivity,?_⟩
  intro ξ μ f e n t
  rcases t with b | ⟨rfl,v⟩
  · exact (min_le_left ..).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le b _) h.le).trans
      (s e n))
  · exact (min_le_right ..).trans (k e v n)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.CellEigen.nonzero
#print axioms MigrationGeometry.Carrier.Frequency.jacobi_bloch_gap
#print axioms MigrationGeometry.Carrier.Frequency.jacobi_periodic_gap
#print axioms MigrationGeometry.Carrier.Frequency.jacobi_gap
