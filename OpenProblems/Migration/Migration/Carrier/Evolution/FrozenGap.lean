import Migration.Carrier.Evolution.InputProjection

/-! # A uniform gap for all active channels and the identity projection away from periodicity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℤ → ℤ → E}
variable {ρ δ : ℝ}

def Allowed (ρ ξ : ℝ) := ρ ≤ ‖Frequency.phase ξ - 1‖ ∨ ξ = 0

def Gap (ρ δ : ℝ) := ∀ {ξ : ℝ} (D : JacobiBasis ξ) (i : D.I),
  Separated ρ ξ (D.μ i) → δ ≤ |D.μ i|

theorem gap_exists (r : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧ Gap ρ δ := by
  obtain ⟨δ,p,h⟩ := jacobi_gap ρ r
  exact ⟨δ,p,fun D i => h (D.eigen i) (D.nonzero i)⟩

theorem active (b : Gap ρ δ) (a : Allowed ρ ξ) (f : ℤ → ℤ → E) (i : D.I) :
    δ ≤ |D.μ i| ∨ Function.swap (resolve D f) i = 0 := by
  by_cases h : D.μ i = 0
  · exact Or.inr (resolve_zero D f h)
  exact Or.inl (b D i (a.imp_right fun e => ⟨e,h⟩))

variable [CompleteSpace E]

theorem project_eq (p : |ξ| ≤ 1) (r : 0 < ρ) (a : ρ ≤ ‖Frequency.phase ξ - 1‖)
    (s : Mixed wt k wt j f) : project D f = f := by
  obtain ⟨δ,l,b⟩ := gap_exists r
  have t (i : D.I) : D.μ i ≠ 0 := abs_pos.mp (l.trans_le (b D i (Or.inl a)))
  funext n
  have e : resolve D f n = analyze ξ D.F (f n) := by
    funext i
    exact if_neg (t i)
  rw [project,restore,e,D.synth_analyze p (s.row n)]

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.gap_exists
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.active
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.project_eq
