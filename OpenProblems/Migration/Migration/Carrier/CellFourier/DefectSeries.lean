import Migration.Carrier.CellFourier.WindingSeries

/-! # Quadratic error for the actual normalized residual in the physical Wiener norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

variable {Y : ℝ → ℝ → ℂ} (d : Control Y (Icc A B) δ)
  (r : Modulation.Cyclic Y) (f : Follows Y (Icc A B))

def profileC (Y : ℝ → ℝ → ℂ) (p : CellPoint) : ℂ := Modulation.profile Y p

include d r

theorem profile_coefficient : Coefficient (Icc A B) δ (profileC Y) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (d.base.profile_smooth hp.2 (d.full r hp))
  intro e
  constructor
  · intro t a x
    simp only [profileC,Modulation.profile,sample_fast Y e t a x,Modulation.Scale.coefficient,
      Modulation.Scale.remainder,Modulation.Scale.tailTerm,transverse,T_period x,k_period x]
  intro x t a
  simp only [profileC,Modulation.profile,r.sample_slow e x t a]

def errorField (Y : ℝ → ℝ → ℂ) (e τ x : ℝ) : ℂ :=
  normalized Y (track Y e) e τ x

include f in
theorem defect_series (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℤ}, 0 < N → (N:ℝ)⁻¹ ∈ Icc (-δ) δ →
      ∀ {a₀ b₀}, Clock A B a₀ b₀ (TwoModes.rate N) → ∃ z : ℤ → Paths a₀ b₀,
      Expansion N j z (errorField Y (N:ℝ)⁻¹) (C * (N:ℝ)⁻¹^2) := by
  obtain ⟨C,m,w⟩ := uniform_series (profile_coefficient d r) j
  refine ⟨C,m,?_⟩
  intro N n v a₀ b₀ g
  have u : (N:ℝ)⁻¹ ≠ 0 := by positivity
  obtain ⟨z,p⟩ := w v u n g
  have t := p.smul (((N:ℝ)⁻¹ ^ 2:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_comm _ C] at t
  refine ⟨_,t.sum,t.bound,?_⟩
  intro τ x
  have a : slowTime (N:ℝ)⁻¹ τ ∈ Icc A B := g.range _ τ.property
  rw [errorField,normalized,d.identity r f v u a x,cellError,Complex.ofReal_mul]
  exact t.value τ x

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.profile_coefficient
#print axioms MigrationGeometry.Carrier.CellFourier.defect_series
